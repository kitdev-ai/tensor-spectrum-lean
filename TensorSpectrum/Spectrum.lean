module

public import TensorSpectrum.Rank
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Strassen's Asymptotic Spectrum of Tensors and Flattening-Rank Spectral Points

This file defines:
- `SpectralPoint K` (also aliased as `AsympSpectrum K`): Strassen spectral points
  `φ : Tensor3 K → ℝ` that are monotone under restriction, additive under `⊕ₜ`,
  multiplicative under `⊠ₜ`, and normalized by `φ ⟨1⟩ₜ = 1`.
- Fundamental consequences: `φ ⟨0⟩ₜ = 0`, `0 ≤ φ T`, `φ ⟨r⟩ₜ = r`, `φ (T^{⊠n}) = (φ T)^n`,
  invariance under `≅ₜ`, sandwich bounds `Q(T) ≤ Q̃(T) ≤ φ T ≤ R̃(T) ≤ R(T)`, and
  monotonicity under asymptotic restriction (`S ≲ₜ T → φ S ≤ φ T`).
- **Main theorem of Layer 1**: `flattenSpectralPoint₁`, `flattenSpectralPoint₂`, and
  `flattenSpectralPoint₃` witness that all three flattening ranks are spectral points
  over every field `K`.
- **Topology of the asymptotic spectrum** (ready for Layer 2): the weak / pointwise-convergence
  topology induced by `DFunLike.coe : SpectralPoint K → (Tensor3 K → ℝ)`, together with proofs
  that `AsympSpectrum K` is nonempty, Hausdorff (`T2Space`), and compact (`CompactSpace`),
  and that `spectralPointSet K ⊆ (Tensor3 K → ℝ)` is closed and compact.
-/

@[expose] public section

open Filter Set Topology
open scoped TensorSpectrum

namespace TensorSpectrum

/-- A Strassen spectral point over a field `K`: a real-valued monotone semiring homomorphism
on 3-tensors normalized at `⟨1⟩ₜ`. -/
structure SpectralPoint (K : Type*) [Field K] where
  toFun : Tensor3 K → ℝ
  mono' : ∀ {S T : Tensor3 K}, S ≤ T → toFun S ≤ toFun T
  map_add' : ∀ S T : Tensor3 K, toFun (S ⊕ₜ T) = toFun S + toFun T
  map_mul' : ∀ S T : Tensor3 K, toFun (S ⊠ₜ T) = toFun S * toFun T
  map_one' : toFun ⟨1⟩ₜ = 1

/-- Strassen's asymptotic spectrum `X(K)` of 3-tensors over a field `K`. -/
abbrev AsympSpectrum (K : Type*) [Field K] := SpectralPoint K

namespace SpectralPoint

variable {K : Type*} [Field K]

instance : FunLike (SpectralPoint K) (Tensor3 K) ℝ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext]
theorem ext {φ ψ : SpectralPoint K} (h : ∀ T : Tensor3 K, φ T = ψ T) : φ = ψ :=
  DFunLike.ext φ ψ h

theorem mono (φ : SpectralPoint K) {S T : Tensor3 K} (h : S ≤ T) : φ S ≤ φ T :=
  φ.mono' h

theorem map_add (φ : SpectralPoint K) (S T : Tensor3 K) : φ (S ⊕ₜ T) = φ S + φ T :=
  φ.map_add' S T

theorem map_mul (φ : SpectralPoint K) (S T : Tensor3 K) : φ (S ⊠ₜ T) = φ S * φ T :=
  φ.map_mul' S T

@[simp]
theorem map_one (φ : SpectralPoint K) : φ ⟨1⟩ₜ = 1 :=
  φ.map_one'

@[simp]
theorem map_zero (φ : SpectralPoint K) : φ ⟨0⟩ₜ = 0 := by
  have h : φ (⟨0⟩ₜ ⊕ₜ ⟨0⟩ₜ) = φ ⟨0⟩ₜ + φ ⟨0⟩ₜ := φ.map_add _ _
  rw [Tensor3.unitTensor_add] at h
  linarith

theorem nonneg (φ : SpectralPoint K) (T : Tensor3 K) : 0 ≤ φ T := by
  rw [← φ.map_zero]
  exact φ.mono (Tensor3.unitTensor_zero_le T)

@[simp]
theorem map_unitTensor (φ : SpectralPoint K) (r : ℕ) : φ ⟨r⟩ₜ = (r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Tensor3.unitTensor_add, φ.map_add, ih, φ.map_one, Nat.cast_succ]

@[simp]
theorem map_tpow (φ : SpectralPoint K) (T : Tensor3 K) (n : ℕ) :
    φ (T.tpow n) = (φ T) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Tensor3.tpow_succ, φ.map_mul, ih, pow_succ]

theorem map_congr (φ : SpectralPoint K) {S T : Tensor3 K} (h : S ≅ₜ T) :
    φ S = φ T :=
  le_antisymm (φ.mono h.1) (φ.mono h.2)

/-- Induced evaluation on the quotient preordered semiring `TensorQuot K`. -/
def toQuotFun (φ : SpectralPoint K) : TensorQuot K → ℝ :=
  Quotient.lift φ (fun _ _ h => φ.map_congr h)

@[simp]
theorem toQuotFun_mk (φ : SpectralPoint K) (T : Tensor3 K) :
    φ.toQuotFun (TensorQuot.mk T) = φ T := rfl

/-! ### Subrank, Rank, and Asymptotic Bounds -/

theorem subrank_le (φ : SpectralPoint K) (T : Tensor3 K) :
    (T.subrank : ℝ) ≤ φ T := by
  rw [← φ.map_unitTensor T.subrank]
  exact φ.mono (Tensor3.unitTensor_subrank_le T)

theorem le_tensorRank (φ : SpectralPoint K) (T : Tensor3 K) :
    φ T ≤ (T.tensorRank : ℝ) := by
  rw [← φ.map_unitTensor T.tensorRank]
  exact φ.mono (Tensor3.le_unitTensor_tensorRank T)

theorem asympSubrank_le (φ : SpectralPoint K) (T : Tensor3 K) :
    T.asympSubrank ≤ φ T := by
  refine le_of_tendsto (Tensor3.tendsto_asympSubrank T) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hle : ((T.tpow n).subrank : ℝ) ≤ (φ T) ^ n := by
    rw [← φ.map_tpow T n]
    exact φ.subrank_le (T.tpow n)
  calc
    ((T.tpow n).subrank : ℝ) ^ (n : ℝ)⁻¹
      ≤ ((φ T) ^ n) ^ (n : ℝ)⁻¹ := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ = φ T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (φ.nonneg T),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]

theorem le_asympRank (φ : SpectralPoint K) (T : Tensor3 K) :
    φ T ≤ T.asympRank := by
  refine ge_of_tendsto (Tensor3.tendsto_asympRank T) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hle : (φ T) ^ n ≤ ((T.tpow n).tensorRank : ℝ) := by
    rw [← φ.map_tpow T n]
    exact φ.le_tensorRank (T.tpow n)
  calc
    φ T
      = ((φ T) ^ n) ^ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (φ.nonneg T),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
    _ ≤ ((T.tpow n).tensorRank : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (φ.nonneg T) n) hle (by positivity)

/-- Complete rank/subrank sandwich for every spectral point:
`Q(T) ≤ Q̃(T) ≤ φ(T) ≤ R̃(T) ≤ R(T)`. -/
theorem sandwich_bounds (φ : SpectralPoint K) (T : Tensor3 K) :
    (T.subrank : ℝ) ≤ T.asympSubrank ∧
    T.asympSubrank ≤ φ T ∧
    φ T ≤ T.asympRank ∧
    T.asympRank ≤ (T.tensorRank : ℝ) :=
  ⟨Tensor3.subrank_le_asympSubrank T, φ.asympSubrank_le T, φ.le_asympRank T,
    Tensor3.asympRank_le_tensorRank T⟩

/-- Every spectral point is monotone with respect to Strassen's asymptotic restriction `≲ₜ`. -/
theorem mono_asymp (φ : SpectralPoint K) {S T : Tensor3 K} (h : S ≲ₜ T) :
    φ S ≤ φ T := by
  rcases h with ⟨e, he, hST⟩
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((e n : ℝ) / (n : ℝ)) * φ T) atTop (𝓝 (1 * φ T)) := by
    have h2' : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((e n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
      have := (Real.continuousAt_const_rpow (a := (2 : ℝ)) (by norm_num)).tendsto.comp he
      simpa only [Function.comp_def, Real.rpow_zero] using this
    exact h2'.mul tendsto_const_nhds
  rw [one_mul] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hpow : (φ S) ^ n ≤ (2 : ℝ) ^ e n * (φ T) ^ n := by
    have := φ.mono (hST n)
    simpa [φ.map_mul, φ.map_tpow, φ.map_unitTensor] using this
  calc
    φ S
      = ((φ S) ^ n) ^ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (φ.nonneg S),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
    _ ≤ ((2 : ℝ) ^ e n * (φ T) ^ n) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (φ.nonneg S) n) hpow (by positivity)
    _ = ((2 : ℝ) ^ e n) ^ (n : ℝ)⁻¹ * ((φ T) ^ n) ^ (n : ℝ)⁻¹ :=
        Real.mul_rpow (by positivity) (pow_nonneg (φ.nonneg T) n)
    _ = (2 : ℝ) ^ ((e n : ℝ) / (n : ℝ)) * φ T := by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          div_eq_mul_inv, ← Real.rpow_natCast (φ T), ← Real.rpow_mul (φ.nonneg T),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]

/-- Every spectral point is monotone with respect to `AsympRestrictPow`. -/
theorem mono_asympPow (φ : SpectralPoint K) {S T : Tensor3 K} (h : S.AsympRestrictPow T) :
    φ S ≤ φ T :=
  φ.mono_asymp h.toAsympRestrict

/-! ### Mode-Symmetry Pullbacks -/

/-- Pullback of a spectral point along cyclic mode permutation `T ↦ T.cycle`. -/
def comapCycle (φ : SpectralPoint K) : SpectralPoint K where
  toFun T := φ T.cycle
  mono' h := φ.mono (Tensor3.cycle_mono h)
  map_add' S T := by rw [Tensor3.cycle_directSum, φ.map_add]
  map_mul' S T := by rw [Tensor3.cycle_kron, φ.map_mul]
  map_one' := by rw [Tensor3.cycle_unitTensor, φ.map_one]

@[simp]
theorem comapCycle_apply (φ : SpectralPoint K) (T : Tensor3 K) :
    φ.comapCycle T = φ T.cycle := rfl

/-! ### Main Result of Layer 1: The Three Flattening Ranks Are Spectral Points -/

/-- Mode-1 flattening rank as a point of Strassen's asymptotic spectrum `AsympSpectrum K`. -/
noncomputable def flattenSpectralPoint₁ : SpectralPoint K where
  toFun T := (T.flattenRank₁ : ℝ)
  mono' h := Nat.cast_le.mpr (Tensor3.flattenRank₁_mono h)
  map_add' S T := by exact_mod_cast Tensor3.flattenRank₁_directSum S T
  map_mul' S T := by exact_mod_cast Tensor3.flattenRank₁_kron S T
  map_one' := by simp

/-- Mode-2 flattening rank as a point of Strassen's asymptotic spectrum `AsympSpectrum K`. -/
noncomputable def flattenSpectralPoint₂ : SpectralPoint K where
  toFun T := (T.flattenRank₂ : ℝ)
  mono' h := Nat.cast_le.mpr (Tensor3.flattenRank₂_mono h)
  map_add' S T := by exact_mod_cast Tensor3.flattenRank₂_directSum S T
  map_mul' S T := by exact_mod_cast Tensor3.flattenRank₂_kron S T
  map_one' := by simp

/-- Mode-3 flattening rank as a point of Strassen's asymptotic spectrum `AsympSpectrum K`. -/
noncomputable def flattenSpectralPoint₃ : SpectralPoint K where
  toFun T := (T.flattenRank₃ : ℝ)
  mono' h := Nat.cast_le.mpr (Tensor3.flattenRank₃_mono h)
  map_add' S T := by exact_mod_cast Tensor3.flattenRank₃_directSum S T
  map_mul' S T := by exact_mod_cast Tensor3.flattenRank₃_kron S T
  map_one' := by simp

@[simp]
theorem flattenSpectralPoint₁_apply (T : Tensor3 K) :
    (flattenSpectralPoint₁ : SpectralPoint K) T = (T.flattenRank₁ : ℝ) := rfl

@[simp]
theorem flattenSpectralPoint₂_apply (T : Tensor3 K) :
    (flattenSpectralPoint₂ : SpectralPoint K) T = (T.flattenRank₂ : ℝ) := rfl

@[simp]
theorem flattenSpectralPoint₃_apply (T : Tensor3 K) :
    (flattenSpectralPoint₃ : SpectralPoint K) T = (T.flattenRank₃ : ℝ) := rfl

theorem flattenSpectralPoint₂_eq_comapCycle :
    (flattenSpectralPoint₂ : SpectralPoint K) = flattenSpectralPoint₁.comapCycle := by
  ext T
  simp [Tensor3.flattenRank₂_eq_flattenRank₁_cycle]

theorem flattenSpectralPoint₃_eq_comapCycle :
    (flattenSpectralPoint₃ : SpectralPoint K) = flattenSpectralPoint₁.comapCycle.comapCycle := by
  ext T
  rfl

/-- Strassen's asymptotic spectrum is always nonempty (witnessed by `flattenSpectralPoint₁`). -/
noncomputable instance : Nonempty (SpectralPoint K) := ⟨flattenSpectralPoint₁⟩

/-! ### Weak / Pointwise-Convergence Topology on `AsympSpectrum K` -/

/-- The weak topology on `SpectralPoint K`: the coarsest topology making every evaluation map
`φ ↦ φ T` continuous (equivalently, the subspace topology from `Tensor3 K → ℝ`). -/
instance : TopologicalSpace (SpectralPoint K) :=
  TopologicalSpace.induced (fun φ : SpectralPoint K => (φ : Tensor3 K → ℝ)) Pi.topologicalSpace

theorem isInducing_coe :
    Topology.IsInducing (fun φ : SpectralPoint K => (φ : Tensor3 K → ℝ)) :=
  ⟨rfl⟩

theorem isEmbedding_coe :
    Topology.IsEmbedding (fun φ : SpectralPoint K => (φ : Tensor3 K → ℝ)) :=
  ⟨isInducing_coe, DFunLike.coe_injective⟩

theorem continuous_coe :
    Continuous (fun φ : SpectralPoint K => (φ : Tensor3 K → ℝ)) :=
  isInducing_coe.continuous

theorem continuous_eval (T : Tensor3 K) :
    Continuous (fun φ : SpectralPoint K => φ T) :=
  (continuous_apply T).comp continuous_coe

theorem continuous_iff_eval {X : Type*} [TopologicalSpace X] {f : X → SpectralPoint K} :
    Continuous f ↔ ∀ T : Tensor3 K, Continuous (fun x => f x T) := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]
  rfl

/-- The asymptotic spectrum `AsympSpectrum K` is Hausdorff. -/
instance : T2Space (SpectralPoint K) :=
  isEmbedding_coe.t2Space

/-- The set of spectral points as a subset of `Tensor3 K → ℝ`. -/
def spectralPointSet (K : Type*) [Field K] : Set (Tensor3 K → ℝ) :=
  Set.range (fun φ : SpectralPoint K => (φ : Tensor3 K → ℝ))

theorem mem_spectralPointSet_iff {f : Tensor3 K → ℝ} :
    f ∈ spectralPointSet K ↔
      (∀ {S T : Tensor3 K}, S ≤ T → f S ≤ f T) ∧
      (∀ S T : Tensor3 K, f (S ⊕ₜ T) = f S + f T) ∧
      (∀ S T : Tensor3 K, f (S ⊠ₜ T) = f S * f T) ∧
      f ⟨1⟩ₜ = 1 := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨fun h => φ.mono h, φ.map_add, φ.map_mul, φ.map_one⟩
  · rintro ⟨hmono, hadd, hmul, hone⟩
    exact ⟨⟨f, hmono, hadd, hmul, hone⟩, rfl⟩

/-- `spectralPointSet K` is a closed subset of `Tensor3 K → ℝ`. -/
theorem isClosed_spectralPointSet : IsClosed (spectralPointSet K) := by
  have heq :
      spectralPointSet K =
        (⋂ (p : { p : Tensor3 K × Tensor3 K // p.1 ≤ p.2 }),
          { f : Tensor3 K → ℝ | f p.1.1 ≤ f p.1.2 }) ∩
        (⋂ (p : Tensor3 K × Tensor3 K),
          { f : Tensor3 K → ℝ | f (p.1 ⊕ₜ p.2) = f p.1 + f p.2 }) ∩
        (⋂ (p : Tensor3 K × Tensor3 K),
          { f : Tensor3 K → ℝ | f (p.1 ⊠ₜ p.2) = f p.1 * f p.2 }) ∩
        { f : Tensor3 K → ℝ | f ⟨1⟩ₜ = 1 } := by
    ext f
    simp only [mem_spectralPointSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall,
      Prod.forall]
    tauto
  rw [heq]
  refine (((isClosed_iInter fun p => isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2)).inter
    (isClosed_iInter fun p => isClosed_eq (continuous_apply (p.1 ⊕ₜ p.2))
      ((continuous_apply p.1).add (continuous_apply p.2)))).inter
    (isClosed_iInter fun p => isClosed_eq (continuous_apply (p.1 ⊠ₜ p.2))
      ((continuous_apply p.1).mul (continuous_apply p.2)))).inter
    (isClosed_eq (continuous_apply ⟨1⟩ₜ) continuous_const)

/-- `spectralPointSet K` is compact in `Tensor3 K → ℝ` (by Tychonoff's theorem, as a closed
subset of `∏_T [0, R(T)]`). -/
theorem isCompact_spectralPointSet : IsCompact (spectralPointSet K) := by
  have hbox : IsCompact (Set.univ.pi fun T : Tensor3 K => Set.Icc (0 : ℝ) (T.tensorRank : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : spectralPointSet K ⊆
      Set.univ.pi fun T : Tensor3 K => Set.Icc (0 : ℝ) (T.tensorRank : ℝ) := by
    rintro _ ⟨φ, rfl⟩ T -
    exact ⟨φ.nonneg T, φ.le_tensorRank T⟩
  exact hbox.of_isClosed_subset isClosed_spectralPointSet hsub

/-- Strassen's compactness theorem: the asymptotic spectrum `AsympSpectrum K` is a compact
Hausdorff space. -/
instance : CompactSpace (SpectralPoint K) := by
  rw [← isCompact_univ_iff]
  have hrange : (fun φ : SpectralPoint K => (φ : Tensor3 K → ℝ)) '' Set.univ = spectralPointSet K :=
    Set.image_univ
  rw [isInducing_coe.isCompact_iff, hrange]
  exact isCompact_spectralPointSet

end SpectralPoint

end TensorSpectrum
