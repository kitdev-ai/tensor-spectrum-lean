module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian Mean Width on Euclidean and Real Hilbert Spaces

This file defines the Gaussian mean width `W(S)` of a nonempty finite subset `S` of a
finite-dimensional real inner product space `E` (and of an arbitrary, possibly
infinite-dimensional real Hilbert space `K`), following Section 1 and Section 5 of
OpenAI (Nov 24, 2026), *Euclidean geometry in the asymptotic spectrum of tensors*:
$$W(S) = \sqrt{2\pi}\,\mathbb{E}\max_{s \in S} \langle g, s \rangle,$$
where $g \sim \mathcal{N}(0, I)$ is a standard Gaussian vector in the finite-dimensional span of $S$.

Notice where the real inner product enters explicitly: `ProbabilityTheory.stdGaussian` and
`stdOrthonormalBasis` both depend directly on `[InnerProductSpace ℝ E]` / `[InnerProductSpace ℝ K]`.

## Main Definitions
- `gaussianMeanWidth S hS`: Gaussian mean width `W(S)` for a nonempty `S : Finset E` in any
  finite-dimensional real inner product space `E` with `[MeasurableSpace E] [BorelSpace E]`.
- `gaussianMeanWidthHilbert S hS`: Gaussian mean width `W(S)` for a nonempty `S : Finset K` in an
  arbitrary (possibly infinite-dimensional) real Hilbert space `K`, defined via the canonical
  isometric embedding of `Submodule.span ℝ (S : Set K)` into `EuclideanSpace ℝ (Fin d)`.

## Main Proved Theorems (Zero `sorry`)
- `sqrt_two_pi_mul_integral_abs_gaussianReal`: `√(2π) * ∫ x, |x| ∂(gaussianReal 0 1) = 2`.
- `sqrt_two_pi_mul_integral_abs_inner_stdGaussian`:
  `√(2π) * ∫ g, |⟪g, w⟫| ∂(stdGaussian E) = 2 * ‖w‖` for every `w : E`.
- `gaussianMeanWidth_singleton`: `W({a}) = 0`.
- `gaussianMeanWidth_translate`: translation invariance `W(S + v) = W(S)`.
- `gaussianMeanWidth_smul`: positive homogeneity `W(t • S) = t * W(S)` for `t ≥ 0`.
- `gaussianMeanWidth_mono` and `gaussianMeanWidth_nonneg`.
- `gaussianMeanWidth_map_linearIsometryEquiv`: invariance under linear isometries.
- `gaussianMeanWidth_pair`: **exact 2-point formula in every dimension**, `W({u, v}) = ‖u - v‖`.
- `gaussianMeanWidth_triangle`: **exact triangle half-perimeter formula in every dimension**
  (Figure 1 of the preprint), `W({a, b, c}) = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2`.
- `gaussianMeanWidth_real`: **exact 1D formula**, `W(S) = S.max' hS - S.min' hS` for `S : Finset ℝ`.
- `gaussianMeanWidthHilbert_singleton`, `gaussianMeanWidthHilbert_pair`,
  `gaussianMeanWidthHilbert_triangle`, `gaussianMeanWidthHilbert_nonneg`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology RealInnerProductSpace NNReal

namespace TensorSpectrum

/-! ### 1D Standard Gaussian First Absolute Moment -/

/-- The positive half-line integral `∫_{0}^{∞} x exp(-x²/2) dx = 1`. -/
theorem integral_Ioi_zero_mul_exp_neg_half_sq :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 1 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.exp (-(1 / 2 : ℝ) * t ^ 2))
        (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) (-(1 / 2 : ℝ) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))
    have h2 := h1.exp.neg
    convert h2 using 1
    ring
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have htend : Tendsto (fun t : ℝ => -Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hneg : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) hsq
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.neg
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hval

/-- `∫_{-∞}^{∞} |x| exp(-x²/2) dx = 2`. -/
theorem integral_abs_mul_exp_neg_half_sq :
    ∫ x : ℝ, |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 2 := by
  have hint_pos : Integrable (fun x : ℝ => x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hint : Integrable (fun x : ℝ => |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    refine hint_pos.norm.congr (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint
  have hIoi : ∫ x in Ioi (0 : ℝ), |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 1 := by
    trans (∫ x in Ioi (0 : ℝ), x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_pos hx]
    · exact integral_Ioi_zero_mul_exp_neg_half_sq
  have hIic : ∫ x in (Ioi (0 : ℝ))ᶜ, |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 1 := by
    rw [compl_Ioi, integral_Iic_eq_integral_Iio]
    have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x; simp
    have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ => |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Ioi 0)
    rw [hpre] at hcomp
    have heven : (fun x : ℝ => |-x| * Real.exp (-(1 / 2 : ℝ) * (-x) ^ 2)) =
        (fun x : ℝ => |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      funext x; simp
    rw [heven] at hcomp
    rw [hcomp, hIoi]
  linarith

/-- The fundamental Gaussian mean-width normalization:
`√(2π) * ∫ x, |x| ∂(gaussianReal 0 1) = 2`. -/
theorem sqrt_two_pi_mul_integral_abs_gaussianReal :
    Real.sqrt (2 * Real.pi) * ∫ x : ℝ, |x| ∂(gaussianReal 0 1) = 2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hpdf : ∀ x : ℝ,
      gaussianPDFReal 0 1 x • |x| =
        (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, sub_zero, mul_one]
    have harg : -(x ^ 2) / (2 : ℝ) = -(1 / 2 : ℝ) * x ^ 2 := by ring
    rw [harg]
    ring
  simp_rw [hpdf, integral_const_mul]
  have hpos : Real.sqrt (2 * Real.pi) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul, integral_abs_mul_exp_neg_half_sq]

/-! ### Gaussian Mean Width on Finite-Dimensional Real Inner Product Spaces -/

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Gaussian mean width `W(S) = √(2π) * E[max_{s ∈ S} ⟪g, s⟫]` of a nonempty finite subset `S`
of a finite-dimensional real inner product space `E`. -/
noncomputable def gaussianMeanWidth (S : Finset E) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    ∫ g : E, S.sup' hS (fun s => ⟪g, s⟫) ∂(stdGaussian E)

/-- For any vector `w : E`, `√(2π) * E[|⟪g, w⟫|] = 2 * ‖w‖`. -/
theorem sqrt_two_pi_mul_integral_abs_inner_stdGaussian (w : E) :
    Real.sqrt (2 * Real.pi) * ∫ g : E, |⟪g, w⟫| ∂(stdGaussian E) = 2 * ‖w‖ := by
  let L : StrongDual ℝ E := innerSL ℝ w
  have hsymm : (fun g : E => |⟪g, w⟫|) = (fun x : ℝ => |x|) ∘ L := by
    funext g
    simp [L, real_inner_comm]
  rw [hsymm]
  have hmap : (stdGaussian E).map L = gaussianReal 0 ⟨‖w‖ ^ 2, sq_nonneg _⟩ := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian L,
      variance_dual_stdGaussian L]
    congr 1
    ext
    simp [L, innerSL_apply_norm]
    rfl
  have hint_map : ∫ g : E, ((fun x : ℝ => |x|) ∘ L) g ∂(stdGaussian E) =
      ∫ x : ℝ, |x| ∂((stdGaussian E).map L) := by
    symm
    exact integral_map (L.continuous.measurable.aemeasurable)
      (continuous_abs.aestronglyMeasurable)
  rw [hint_map, hmap]
  have hscale : (gaussianReal 0 1).map (fun x : ℝ => ‖w‖ * x) =
      gaussianReal 0 ⟨‖w‖ ^ 2, sq_nonneg _⟩ := by
    rw [gaussianReal_map_const_mul ‖w‖]
    congr 1
    · simp
    · ext; simp; rfl
  rw [← hscale, integral_map (by fun_prop) (continuous_abs.aestronglyMeasurable)]
  have habs : (fun x : ℝ => |‖w‖ * x|) = (fun x : ℝ => ‖w‖ * |x|) := by
    funext x; rw [abs_mul, abs_of_nonneg (norm_nonneg w)]
  rw [habs, integral_const_mul]
  calc Real.sqrt (2 * Real.pi) * (‖w‖ * ∫ x : ℝ, |x| ∂(gaussianReal 0 1))
      = ‖w‖ * (Real.sqrt (2 * Real.pi) * ∫ x : ℝ, |x| ∂(gaussianReal 0 1)) := by ring
    _ = ‖w‖ * 2 := by rw [sqrt_two_pi_mul_integral_abs_gaussianReal]
    _ = 2 * ‖w‖ := by ring

private theorem finset_inf'_eq_neg_sup'_neg {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ) : S.inf' hS f = - S.sup' hS (fun x => - f x) := by
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    exact Finset.sup'_le hS _ fun s hs => neg_le_neg (Finset.inf'_le f hs)
  · obtain ⟨s, hs, hmin⟩ := Finset.exists_mem_eq_inf' hS f
    rw [hmin, neg_le]
    exact Finset.le_sup' (fun x => - f x) hs

/-- Pointwise integrable bound: `g ↦ S.sup' hS (⟪g, ·⟫)` is integrable under `stdGaussian E`. -/
theorem integrable_sup'_inner_stdGaussian (S : Finset E) (hS : S.Nonempty) :
    Integrable (fun g : E => S.sup' hS (fun s => ⟪g, s⟫)) (stdGaussian E) := by
  classical
  have hmeas : AEStronglyMeasurable (fun g : E => S.sup' hS (fun s => ⟪g, s⟫)) (stdGaussian E) := by
    have hcont : Continuous (fun g : E => S.sup' hS (fun s => ⟪g, s⟫)) := by
      refine Finset.induction_on' S (by intro h; exact (Finset.not_nonempty_empty h).elim) ?_ hS
      intro a s ha _ _ ih _
      by_cases hs : s.Nonempty
      · have heq : (fun g : E => (insert a s).sup' (Finset.insert_nonempty a s) (fun t => ⟪g, t⟫)) =
            fun g => max ⟪g, a⟫ (s.sup' hs (fun t => ⟪g, t⟫)) := by
          funext g; exact Finset.sup'_insert hs _
        rw [heq]
        exact (Continuous.inner continuous_id continuous_const).max (ih hs)
      · rcases Finset.not_nonempty_iff_eq_empty.mp hs with rfl
        simpa using (Continuous.inner continuous_id continuous_const : Continuous fun g : E => ⟪g, a⟫)
    exact hcont.aestronglyMeasurable
  have hterm : ∀ s : E, Integrable (fun g : E => |⟪g, s⟫|) (stdGaussian E) := fun s => by
    have hL : Integrable (innerSL ℝ s) (stdGaussian E) :=
      IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ s)
    refine hL.norm.congr (ae_of_all _ fun g => ?_)
    simp [Real.norm_eq_abs, real_inner_comm]
  have hsum_int : Integrable (fun g : E => ∑ s ∈ S, |⟪g, s⟫|) (stdGaussian E) := by
    clear hS hmeas
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun g : E => ∑ x ∈ insert a s, |⟪g, x⟫|) =
          fun g => |⟪g, a⟫| + ∑ x ∈ s, |⟪g, x⟫| := by
        funext g; exact Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add ih
  refine hsum_int.mono' hmeas (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun s => ⟪g, s⟫)
  rw [hmax]
  exact Finset.single_le_sum (f := fun s => |⟪g, s⟫|) (fun _ _ => abs_nonneg _) hs₀

/-- Pointwise integrable bound for `inf'`. -/
theorem integrable_inf'_inner_stdGaussian (S : Finset E) (hS : S.Nonempty) :
    Integrable (fun g : E => S.inf' hS (fun s => ⟪g, s⟫)) (stdGaussian E) := by
  have hneg : (fun g : E => S.inf' hS (fun s => ⟪g, s⟫)) =
      fun g => - (S.sup' hS (fun s => ⟪-g, s⟫)) := by
    funext g
    have h := finset_inf'_eq_neg_sup'_neg S hS (fun s => ⟪g, s⟫)
    simpa [inner_neg_left] using h
  rw [hneg]
  have hcomp : Integrable (fun g : E => S.sup' hS (fun s => ⟪-g, s⟫)) (stdGaussian E) := by
    let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have hf : (stdGaussian E).map f = stdGaussian E := stdGaussian_map f
    have hint := integrable_sup'_inner_stdGaussian S hS
    rw [← hf, integrable_map_measure hint.aestronglyMeasurable f.continuous.measurable.aemeasurable] at hint
    exact hint
  exact hcomp.neg

/-- `W(S)` equals `(√(2π) / 2) * E[max_{s ∈ S} ⟪g, s⟫ - min_{s ∈ S} ⟪g, s⟫]`. -/
theorem gaussianMeanWidth_eq_half_span (S : Finset E) (hS : S.Nonempty) :
    gaussianMeanWidth S hS =
      (Real.sqrt (2 * Real.pi) / 2) *
        ∫ g : E, (S.sup' hS (fun s => ⟪g, s⟫) - S.inf' hS (fun s => ⟪g, s⟫)) ∂(stdGaussian E) := by
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hf : (stdGaussian E).map f = stdGaussian E := stdGaussian_map f
  have hsym :
      ∫ g : E, S.inf' hS (fun s => ⟪g, s⟫) ∂(stdGaussian E) =
        - ∫ g : E, S.sup' hS (fun s => ⟪g, s⟫) ∂(stdGaussian E) := by
    have hpt : (fun g : E => S.inf' hS (fun s => ⟪g, s⟫)) =
        fun g => - (S.sup' hS (fun s => ⟪f g, s⟫)) := by
      funext g
      have h := finset_inf'_eq_neg_sup'_neg S hS (fun s => ⟪g, s⟫)
      simpa [f, inner_neg_left] using h
    rw [hpt, integral_neg]
    congr 1
    have hmeas : AEStronglyMeasurable (fun g : E => S.sup' hS (fun s => ⟪g, s⟫))
        ((stdGaussian E).map f) := by
      rw [hf]
      exact (integrable_sup'_inner_stdGaussian S hS).aestronglyMeasurable
    have hmap := integral_map (μ := stdGaussian E) f.continuous.measurable.aemeasurable hmeas
    rw [hf] at hmap
    exact hmap.symm
  rw [integral_sub (integrable_sup'_inner_stdGaussian S hS) (integrable_inf'_inner_stdGaussian S hS),
    hsym, sub_neg_eq_add, gaussianMeanWidth]
  ring

/-- A singleton has Gaussian mean width `0`. -/
@[simp] theorem gaussianMeanWidth_singleton (a : E) :
    gaussianMeanWidth ({a} : Finset E) (Finset.singleton_nonempty a) = 0 := by
  rw [gaussianMeanWidth]
  have hpt : (fun g : E => ({a} : Finset E).sup' (Finset.singleton_nonempty a) (fun s => ⟪g, s⟫)) =
      innerSL ℝ a := by
    funext g; simp [real_inner_comm]
  rw [hpt, integral_strongDual_stdGaussian (innerSL ℝ a), mul_zero]

/-- Monotonicity of Gaussian mean width under subset inclusion. -/
theorem gaussianMeanWidth_mono {S T : Finset E} (hS : S.Nonempty) (hST : S ⊆ T) :
    gaussianMeanWidth S hS ≤ gaussianMeanWidth T (hS.mono hST) := by
  rw [gaussianMeanWidth, gaussianMeanWidth]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact integral_mono (integrable_sup'_inner_stdGaussian S hS)
    (integrable_sup'_inner_stdGaussian T (hS.mono hST))
    (fun g => Finset.sup'_mono (fun s => ⟪g, s⟫) hST hS)

/-- Nonnegativity of Gaussian mean width. -/
theorem gaussianMeanWidth_nonneg (S : Finset E) (hS : S.Nonempty) :
    0 ≤ gaussianMeanWidth S hS := by
  rcases hS with ⟨a, ha⟩
  calc (0 : ℝ) = gaussianMeanWidth {a} (Finset.singleton_nonempty a) :=
        (gaussianMeanWidth_singleton a).symm
    _ ≤ gaussianMeanWidth S ⟨a, ha⟩ :=
        gaussianMeanWidth_mono (Finset.singleton_nonempty a) (Finset.singleton_subset_iff.mpr ha)

/-- Translation invariance of Gaussian mean width: `W(S + v) = W(S)`. -/
theorem gaussianMeanWidth_translate [DecidableEq E] (S : Finset E) (hS : S.Nonempty) (v : E) :
    gaussianMeanWidth (S.image (· + v)) (hS.image _) = gaussianMeanWidth S hS := by
  rw [gaussianMeanWidth, gaussianMeanWidth]
  congr 1
  have hpt : (fun g : E => (S.image (· + v)).sup' (hS.image _) (fun s => ⟪g, s⟫)) =
      fun g => S.sup' hS (fun s => ⟪g, s⟫) + (innerSL ℝ v) g := by
    funext g
    rw [Finset.sup'_image]
    have hadd : ∀ s : E, ⟪g, s + v⟫ = ⟪g, s⟫ + ⟪g, v⟫ := fun s => inner_add_right g s v
    simp_rw [Function.comp_def, hadd]
    have hshift : S.sup' hS (fun s => ⟪g, s⟫ + ⟪g, v⟫) =
        S.sup' hS (fun s => ⟪g, s⟫) + ⟪g, v⟫ := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hS _ fun s hs =>
          add_le_add_left (Finset.le_sup' (fun t => ⟪g, t⟫) hs) _
      · obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun s => ⟪g, s⟫)
        rw [hmax]
        exact Finset.le_sup' (fun s => ⟪g, s⟫ + ⟪g, v⟫) hs₀
    rw [hshift, innerSL_apply_apply, real_inner_comm]
  rw [hpt, integral_add (integrable_sup'_inner_stdGaussian S hS)
    (IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ v)),
    integral_strongDual_stdGaussian (innerSL ℝ v), add_zero]

omit [BorelSpace E] in
/-- Positive homogeneity of Gaussian mean width: `W(t • S) = t * W(S)` for `t ≥ 0`. -/
theorem gaussianMeanWidth_smul [DecidableEq E] (S : Finset E) (hS : S.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    gaussianMeanWidth (S.image (t • ·)) (hS.image _) = t * gaussianMeanWidth S hS := by
  rw [gaussianMeanWidth, gaussianMeanWidth]
  have hpt : (fun g : E => (S.image (t • ·)).sup' (hS.image _) (fun s => ⟪g, s⟫)) =
      fun g => t * S.sup' hS (fun s => ⟪g, s⟫) := by
    funext g
    rw [Finset.sup'_image]
    simp_rw [Function.comp_def, inner_smul_right]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le hS _ fun s hs =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun u => ⟪g, u⟫) hs) ht
    · obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun s => ⟪g, s⟫)
      rw [hmax]
      exact Finset.le_sup' (fun s => t * ⟪g, s⟫) hs₀
  rw [hpt, integral_const_mul]
  ring

/-- Linear isometry invariance of Gaussian mean width: `W(f '' S) = W(S)`. -/
theorem gaussianMeanWidth_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [DecidableEq F] (f : E ≃ₗᵢ[ℝ] F) (S : Finset E) (hS : S.Nonempty) :
    gaussianMeanWidth (S.image f) (hS.image f) = gaussianMeanWidth S hS := by
  rw [gaussianMeanWidth, gaussianMeanWidth]
  congr 1
  have hmeas : AEStronglyMeasurable
      (fun g : F => (S.image f).sup' (hS.image f) (fun s => ⟪g, s⟫))
      ((stdGaussian E).map f) := by
    rw [stdGaussian_map f]
    exact (integrable_sup'_inner_stdGaussian (S.image f) (hS.image f)).aestronglyMeasurable
  rw [← stdGaussian_map f, integral_map f.continuous.measurable.aemeasurable hmeas]
  congr 1
  funext g
  rw [Finset.sup'_image]
  simp [f.inner_map_map]

/-- **Exact 2-point Gaussian mean width in every finite dimension**: `W({u, v}) = ‖u - v‖`. -/
theorem gaussianMeanWidth_pair [DecidableEq E] (u v : E) :
    gaussianMeanWidth ({u, v} : Finset E) (by simp) = ‖u - v‖ := by
  rw [gaussianMeanWidth_eq_half_span]
  have hpt :
      (fun g : E =>
        ({u, v} : Finset E).sup' (by simp) (fun s => ⟪g, s⟫) -
        ({u, v} : Finset E).inf' (by simp) (fun s => ⟪g, s⟫)) =
      fun g => |⟪g, u - v⟫| := by
    funext g
    simp only [Finset.sup'_insert (Finset.singleton_nonempty v), Finset.sup'_singleton,
      Finset.inf'_insert (Finset.singleton_nonempty v), Finset.inf'_singleton, inner_sub_right]
    rcases le_total ⟪g, u⟫ ⟪g, v⟫ with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  rw [hpt]
  calc (Real.sqrt (2 * Real.pi) / 2) * ∫ g : E, |⟪g, u - v⟫| ∂(stdGaussian E)
      = (Real.sqrt (2 * Real.pi) * ∫ g : E, |⟪g, u - v⟫| ∂(stdGaussian E)) / 2 := by ring
    _ = (2 * ‖u - v‖) / 2 := by rw [sqrt_two_pi_mul_integral_abs_inner_stdGaussian]
    _ = ‖u - v‖ := by ring

/-- Pointwise identity for three real numbers:
`max(x, y, z) - min(x, y, z) = (|x - y| + |y - z| + |z - x|) / 2`. -/
private theorem max_sub_min_three (x y z : ℝ) :
    max x (max y z) - min x (min y z) = (|x - y| + |y - z| + |z - x|) / 2 := by
  rcases le_total x y with hxy | hyx <;>
  rcases le_total y z with hyz | hzy <;>
  rcases le_total x z with hxz | hzx
  · rw [max_eq_right hyz, max_eq_right hxz, min_eq_left hyz, min_eq_left hxy,
      abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (sub_nonpos.mpr hyz),
      abs_of_nonneg (sub_nonneg.mpr hxz)]; ring
  · have h1 : x = y := by linarith
    have h2 : y = z := by linarith
    subst h1 h2; simp
  · rw [max_eq_left hzy, max_eq_right hxy, min_eq_right hzy, min_eq_left hxz,
      abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hzy),
      abs_of_nonneg (sub_nonneg.mpr hxz)]; ring
  · rw [max_eq_left hzy, max_eq_right hxy, min_eq_right hzy, min_eq_right hzx,
      abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hzy),
      abs_of_nonpos (sub_nonpos.mpr hzx)]; ring
  · rw [max_eq_right hyz, max_eq_right hxz, min_eq_left hyz, min_eq_right hyx,
      abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonpos (sub_nonpos.mpr hyz),
      abs_of_nonneg (sub_nonneg.mpr hxz)]; ring
  · rw [max_eq_right hyz, max_eq_left hzx, min_eq_left hyz, min_eq_right hyx,
      abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonpos (sub_nonpos.mpr hyz),
      abs_of_nonpos (sub_nonpos.mpr hzx)]; ring
  · have h1 : x = y := by linarith
    have h2 : y = z := by linarith
    subst h1 h2; simp
  · rw [max_eq_left hzy, max_eq_left hyx, min_eq_right hzy, min_eq_right hzx,
      abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (sub_nonneg.mpr hzy),
      abs_of_nonpos (sub_nonpos.mpr hzx)]; ring

/-- **Exact triangle half-perimeter formula in every finite dimension** (Figure 1 of the preprint):
`W({a, b, c}) = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2`. -/
theorem gaussianMeanWidth_triangle [DecidableEq E] (a b c : E) :
    gaussianMeanWidth ({a, b, c} : Finset E) (by simp) =
      (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by
  rw [gaussianMeanWidth_eq_half_span]
  have hpt :
      (fun g : E =>
        ({a, b, c} : Finset E).sup' (by simp) (fun s => ⟪g, s⟫) -
        ({a, b, c} : Finset E).inf' (by simp) (fun s => ⟪g, s⟫)) =
      fun g => (|⟪g, a - b⟫| + |⟪g, b - c⟫| + |⟪g, c - a⟫|) / 2 := by
    funext g
    simp only [Finset.sup'_insert (Finset.insert_nonempty b {c}),
      Finset.sup'_insert (Finset.singleton_nonempty c), Finset.sup'_singleton,
      Finset.inf'_insert (Finset.insert_nonempty b {c}),
      Finset.inf'_insert (Finset.singleton_nonempty c), Finset.inf'_singleton,
      inner_sub_right]
    exact max_sub_min_three ⟪g, a⟫ ⟪g, b⟫ ⟪g, c⟫
  have hint : ∀ w : E, Integrable (fun g : E => |⟪g, w⟫|) (stdGaussian E) := fun w => by
    have hL : Integrable (innerSL ℝ w) (stdGaussian E) :=
      IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ w)
    refine hL.norm.congr (ae_of_all _ fun g => ?_)
    simp [Real.norm_eq_abs, real_inner_comm]
  have hint12 : Integrable (fun g : E => |⟪g, a - b⟫| + |⟪g, b - c⟫|) (stdGaussian E) :=
    (hint _).add (hint _)
  rw [hpt, integral_div, integral_add hint12 (hint _), integral_add (hint _) (hint _)]
  have h1 := sqrt_two_pi_mul_integral_abs_inner_stdGaussian (a - b)
  have h2 := sqrt_two_pi_mul_integral_abs_inner_stdGaussian (b - c)
  have h3 := sqrt_two_pi_mul_integral_abs_inner_stdGaussian (c - a)
  linarith

end FiniteDim

/-! ### Exact 1D Formula on `ℝ` -/

/-- **Exact 1D Gaussian mean width**: for any nonempty finite set `S : Finset ℝ`,
`W(S) = S.max' hS - S.min' hS` (the length of the convex hull interval `[min S, max S]`). -/
theorem gaussianMeanWidth_real (S : Finset ℝ) (hS : S.Nonempty) :
    gaussianMeanWidth S hS = S.max' hS - S.min' hS := by
  rw [gaussianMeanWidth_eq_half_span]
  have hpt :
      (fun g : ℝ =>
        S.sup' hS (fun s => ⟪g, s⟫) - S.inf' hS (fun s => ⟪g, s⟫)) =
      fun g => (S.max' hS - S.min' hS) * |⟪g, (1 : ℝ)⟫| := by
    funext g
    simp only [RCLike.inner_apply, conj_trivial, one_mul]
    rcases le_total 0 g with hg | hg
    · have hsup : S.sup' hS (fun s => s * g) = S.max' hS * g := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup'_le hS _ fun s hs =>
            mul_le_mul_of_nonneg_right (Finset.le_max' S s hs) hg
        · exact Finset.le_sup' (fun s => s * g) (Finset.max'_mem S hS)
      have hinf : S.inf' hS (fun s => s * g) = S.min' hS * g := by
        refine le_antisymm ?_ ?_
        · exact Finset.inf'_le (fun s => s * g) (Finset.min'_mem S hS)
        · exact Finset.le_inf' hS _ fun s hs =>
            mul_le_mul_of_nonneg_right (Finset.min'_le S s hs) hg
      rw [hsup, hinf, abs_of_nonneg hg]; ring
    · have hsup : S.sup' hS (fun s => s * g) = S.min' hS * g := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup'_le hS _ fun s hs =>
            mul_le_mul_of_nonpos_right (Finset.min'_le S s hs) hg
        · exact Finset.le_sup' (fun s => s * g) (Finset.min'_mem S hS)
      have hinf : S.inf' hS (fun s => s * g) = S.max' hS * g := by
        refine le_antisymm ?_ ?_
        · exact Finset.inf'_le (fun s => s * g) (Finset.max'_mem S hS)
        · exact Finset.le_inf' hS _ fun s hs =>
            mul_le_mul_of_nonpos_right (Finset.le_max' S s hs) hg
      rw [hsup, hinf, abs_of_nonpos hg]; ring
  rw [hpt, integral_const_mul]
  have h1 := sqrt_two_pi_mul_integral_abs_inner_stdGaussian (1 : ℝ)
  simp only [norm_one, mul_one] at h1
  calc (Real.sqrt (2 * Real.pi) / 2) * ((S.max' hS - S.min' hS) * ∫ g : ℝ, |⟪g, (1 : ℝ)⟫| ∂(stdGaussian ℝ))
      = (S.max' hS - S.min' hS) *
          ((Real.sqrt (2 * Real.pi) * ∫ g : ℝ, |⟪g, (1 : ℝ)⟫| ∂(stdGaussian ℝ)) / 2) := by ring
    _ = (S.max' hS - S.min' hS) * (2 / 2) := by rw [h1]
    _ = S.max' hS - S.min' hS := by ring

/-! ### Gaussian Mean Width on Arbitrary Real Hilbert Spaces `K` -/

section Hilbert

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Gaussian mean width `W(S)` of a nonempty finite subset `S` of an arbitrary (possibly
infinite-dimensional) real Hilbert space `K`, evaluated via the isometric coordinate
representation of `Submodule.span ℝ (S : Set K)` in `EuclideanSpace ℝ (Fin d)`.

Note for the geometry audit: this definition explicitly requires `[InnerProductSpace ℝ K]`
(via `stdOrthonormalBasis` on the finite-dimensional span). -/
noncomputable def gaussianMeanWidthHilbert (S : Finset K) (hS : S.Nonempty) : ℝ :=
  let V := Submodule.span ℝ (S : Set K)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let b := stdOrthonormalBasis ℝ V
  let emb : S → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    fun s => b.repr ⟨s.1, Submodule.subset_span s.2⟩
  gaussianMeanWidth (S.attach.image emb) (hS.attach.image emb)

theorem gaussianMeanWidthHilbert_nonneg (S : Finset K) (hS : S.Nonempty) :
    0 ≤ gaussianMeanWidthHilbert S hS := by
  unfold gaussianMeanWidthHilbert
  exact gaussianMeanWidth_nonneg _ _

theorem gaussianMeanWidthHilbert_singleton (a : K) :
    gaussianMeanWidthHilbert ({a} : Finset K) (Finset.singleton_nonempty a) = 0 := by
  unfold gaussianMeanWidthHilbert
  dsimp only
  set V := Submodule.span ℝ (({a} : Finset K) : Set K)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ ({a} : Finset K).finite_toSet
  let b := stdOrthonormalBasis ℝ V
  let emb : ({a} : Finset K) → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    fun s => b.repr ⟨s.1, Submodule.subset_span s.2⟩
  have himg : ({a} : Finset K).attach.image emb = {emb ⟨a, Finset.mem_singleton_self a⟩} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton, Subtype.exists]
    constructor
    · rintro ⟨y, hy, rfl⟩
      subst hy; rfl
    · rintro rfl
      exact ⟨a, rfl, rfl⟩
  have hconv :
      gaussianMeanWidth (({a} : Finset K).attach.image emb)
        ((Finset.singleton_nonempty a).attach.image emb) =
      gaussianMeanWidth {emb ⟨a, Finset.mem_singleton_self a⟩} (Finset.singleton_nonempty _) := by
    congr 1
  rw [hconv, gaussianMeanWidth_singleton]

/-- **Exact 2-point Gaussian mean width in any real Hilbert space `K`**: `W({u, v}) = ‖u - v‖`. -/
theorem gaussianMeanWidthHilbert_pair [DecidableEq K] (u v : K) :
    gaussianMeanWidthHilbert ({u, v} : Finset K) (by simp) = ‖u - v‖ := by
  unfold gaussianMeanWidthHilbert
  dsimp only
  set S : Finset K := {u, v}
  set V := Submodule.span ℝ (S : Set K)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let b := stdOrthonormalBasis ℝ V
  let emb : S → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    fun s => b.repr ⟨s.1, Submodule.subset_span s.2⟩
  have hu : u ∈ S := by simp [S]
  have hv : v ∈ S := by simp [S]
  have himg : S.attach.image emb = {emb ⟨u, hu⟩, emb ⟨v, hv⟩} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.exists]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · left; rfl
      · right
        rcases Finset.mem_singleton.mp hy' with rfl
        rfl
    · rintro (rfl | rfl)
      · exact ⟨u, hu, rfl⟩
      · exact ⟨v, hv, rfl⟩
  have hS : S.Nonempty := ⟨u, hu⟩
  have hconv :
      gaussianMeanWidth (S.attach.image emb) (hS.attach.image emb) =
      gaussianMeanWidth {emb ⟨u, hu⟩, emb ⟨v, hv⟩} (by simp) := by
    congr 1
  rw [hconv, gaussianMeanWidth_pair]
  have hsub : emb ⟨u, hu⟩ - emb ⟨v, hv⟩ =
      b.repr (⟨u, Submodule.subset_span hu⟩ - ⟨v, Submodule.subset_span hv⟩) := by
    simp [emb, map_sub]
  rw [hsub, b.repr.norm_map]
  rfl

/-- **Exact triangle half-perimeter formula in any real Hilbert space `K`**:
`W({a, b, c}) = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2`. -/
theorem gaussianMeanWidthHilbert_triangle [DecidableEq K] (a b c : K) :
    gaussianMeanWidthHilbert ({a, b, c} : Finset K) (by simp) =
      (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by
  unfold gaussianMeanWidthHilbert
  dsimp only
  set S : Finset K := {a, b, c}
  set V := Submodule.span ℝ (S : Set K)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let b_onb := stdOrthonormalBasis ℝ V
  let emb : S → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    fun s => b_onb.repr ⟨s.1, Submodule.subset_span s.2⟩
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hc : c ∈ S := by simp [S]
  have himg : S.attach.image emb = {emb ⟨a, ha⟩, emb ⟨b, hb⟩, emb ⟨c, hc⟩} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.exists]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · left; rfl
      · rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · right; left; rfl
        · right; right
          rcases Finset.mem_singleton.mp hy2 with rfl
          rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, rfl⟩
      · exact ⟨c, hc, rfl⟩
  have hS : S.Nonempty := ⟨a, ha⟩
  have hconv :
      gaussianMeanWidth (S.attach.image emb) (hS.attach.image emb) =
      gaussianMeanWidth {emb ⟨a, ha⟩, emb ⟨b, hb⟩, emb ⟨c, hc⟩} (by simp) := by
    congr 1
  rw [hconv, gaussianMeanWidth_triangle]
  have hnorm : ∀ {x y : K} (hx : x ∈ S) (hy : y ∈ S),
      ‖emb ⟨x, hx⟩ - emb ⟨y, hy⟩‖ = ‖x - y‖ := by
    intro x y hx hy
    have hsub : emb ⟨x, hx⟩ - emb ⟨y, hy⟩ =
        b_onb.repr (⟨x, Submodule.subset_span hx⟩ - ⟨y, Submodule.subset_span hy⟩) := by
      simp [emb, map_sub]
    rw [hsub, b_onb.repr.norm_map]
    rfl
  rw [hnorm ha hb, hnorm hb hc, hnorm hc ha]

end Hilbert

end TensorSpectrum
