module

public import TensorSpectrum.MatMul
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Strassen's Support Functionals and Oblique / Tight Tensors

This file introduces Strassen's (1991) combinatorial and information-theoretic framework
for constructing spectral points on oblique and tight tensors:

- `support T`: the finite set of nonzero coordinate triples `(i, j, k)` of `T`.
- `IsOblique T`: `support T` is an antichain under the product order induced by some
  triple of injective maps into `ℤ` (equivalently, some reordering of the three bases).
- `IsTight T`: there exist injective maps `α : Fin dim₁ → ℤ`, `β : Fin dim₂ → ℤ`,
  `γ : Fin dim₃ → ℤ` such that `α i + β j + γ k = 0` on `support T`.
- `IsTight.isOblique`, `isTight_unitTensor`, `isOblique_unitTensor`,
  `isTight_matMulTensor`, `isOblique_matMulTensor`.
- `Simplex3`: probability weights `θ = (θ₀, θ₁, θ₂)` on the 3 modes.
- `SupportDist T`: probability distributions supported on `support T`, with marginals
  `marginal₁`, `marginal₂`, `marginal₃` and binary Shannon entropy `shannonEntropy`.
- `basisSupportFunctional θ T` (`ρ_θ(T)`): `sup_{P on supp(T)} 2^{∑_i θ_i H(P_i)}`.
- `lowerSupportFunctional θ T` (`ζ_θ(T)`): infimum of `ρ_θ((A ⊗ B ⊗ C)·T)` over invertible
  local basis changes `(A, B, C) ∈ GL(dim₁) × GL(dim₂) × GL(dim₃)`.
- `upperSupportFunctional θ T` (`ζ^θ(T)`): infimum of `ρ_θ(S)` over tensors `S` with `T ≤ S`.
- `shannonEntropy_nonneg`, `shannonEntropy_le_logb_card`, `shannonEntropy_uniform`, and
  `basisSupportFunctional_unitTensor : basisSupportFunctional θ ⟨r⟩ₜ = r`.

## References
- V. Strassen, *Degeneration and complexity of bilinear maps: some asymptotic spectra*,
  J. reine angew. Math. 413 (1991), 127–180.
- M. Christandl, P. Vrana, J. Zuiddam, *Universal points in the asymptotic spectrum of tensors*,
  J. Amer. Math. Soc. 36 (2023), 31–79 (arXiv:1709.07851).
- A. Wigderson, J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*,
  survey (2022).
-/

@[expose] public section

open scoped BigOperators TensorSpectrum

namespace TensorSpectrum

namespace Tensor3

section ObliqueAndTight

variable {K : Type*} [CommSemiring K]

/-- The support of a 3-tensor `T`: all coordinate triples `(i, j, k)` with `T.entry i j k ≠ 0`. -/
noncomputable def support (T : Tensor3 K) :
    Finset (Fin T.dim₁ × Fin T.dim₂ × Fin T.dim₃) :=
  open Classical in
  Finset.univ.filter fun x => T.entry x.1 x.2.1 x.2.2 ≠ 0

theorem mem_support_iff (T : Tensor3 K) (x : Fin T.dim₁ × Fin T.dim₂ × Fin T.dim₃) :
    x ∈ T.support ↔ T.entry x.1 x.2.1 x.2.2 ≠ 0 := by
  classical
  simp [support]

/-- `T` is oblique with respect to coordinate orderings `(α, β, γ)` if `support T` is an
antichain under the coordinatewise order `(α i, β j, γ k)`. -/
def IsObliqueIn (T : Tensor3 K)
    (α : Fin T.dim₁ → ℤ) (β : Fin T.dim₂ → ℤ) (γ : Fin T.dim₃ → ℤ) : Prop :=
  Function.Injective α ∧ Function.Injective β ∧ Function.Injective γ ∧
  ∀ x ∈ T.support, ∀ y ∈ T.support,
    α x.1 ≤ α y.1 → β x.2.1 ≤ β y.2.1 → γ x.2.2 ≤ γ y.2.2 → x = y

/-- Strassen's obliqueness condition: `support T` is an antichain under some reordering of the
three coordinate bases. -/
def IsOblique (T : Tensor3 K) : Prop :=
  ∃ (α : Fin T.dim₁ → ℤ) (β : Fin T.dim₂ → ℤ) (γ : Fin T.dim₃ → ℤ),
    T.IsObliqueIn α β γ

/-- Strassen's tightness condition: there exist injective maps `α, β, γ` into `ℤ` such that
`α i + β j + γ k = 0` for all `(i, j, k) ∈ support T`. -/
def IsTight (T : Tensor3 K) : Prop :=
  ∃ (α : Fin T.dim₁ → ℤ) (β : Fin T.dim₂ → ℤ) (γ : Fin T.dim₃ → ℤ),
    Function.Injective α ∧ Function.Injective β ∧ Function.Injective γ ∧
    ∀ x ∈ T.support, α x.1 + β x.2.1 + γ x.2.2 = 0

/-- Every tight tensor is oblique (Strassen 1991). -/
theorem IsTight.isOblique {T : Tensor3 K} (h : T.IsTight) : T.IsOblique := by
  rcases h with ⟨α, β, γ, hα, hβ, hγ, hsum⟩
  refine ⟨α, β, γ, hα, hβ, hγ, fun x hx y hy h1 h2 h3 => ?_⟩
  have hsx := hsum x hx
  have hsy := hsum y hy
  have e1 : α x.1 = α y.1 := by omega
  have e2 : β x.2.1 = β y.2.1 := by omega
  have e3 : γ x.2.2 = γ y.2.2 := by omega
  exact Prod.ext (hα e1) (Prod.ext (hβ e2) (hγ e3))

/-- Every unit tensor `⟨r⟩ₜ` is tight (witnessed by `α(i) = i`, `β(j) = j`, `γ(k) = -2k`). -/
theorem isTight_unitTensor (r : ℕ) : (⟨r⟩ₜ : Tensor3 K).IsTight := by
  refine ⟨fun i => (i.val : ℤ), fun j => (j.val : ℤ), fun k => -2 * (k.val : ℤ),
    ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ h; dsimp only at h; exact Fin.ext (by omega)
  · intro j₁ j₂ h; dsimp only at h; exact Fin.ext (by omega)
  · intro k₁ k₂ h; dsimp only at h; exact Fin.ext (by omega)
  · rintro ⟨i, j, k⟩ hx
    rw [mem_support_iff] at hx
    have hijk : i = j ∧ j = k := by
      by_contra hn
      exact hx (by simp [hn])
    rcases hijk with ⟨rfl, rfl⟩
    dsimp only
    ring

theorem isOblique_unitTensor (r : ℕ) : (⟨r⟩ₜ : Tensor3 K).IsOblique :=
  (isTight_unitTensor r).isOblique

/-- Every rectangular matrix multiplication tensor `⟨a, b, c⟩ₘ` is tight (Strassen 1991). -/
theorem isTight_matMulTensor (a b c : ℕ) : (⟨a, b, c⟩ₘ : Tensor3 K).IsTight := by
  let M : ℤ := (max a (max b c) + 1 : ℕ)
  have hMa : (a : ℤ) < M := by dsimp only [M]; omega
  have hMb : (b : ℤ) < M := by dsimp only [M]; omega
  have hMc : (c : ℤ) < M := by dsimp only [M]; omega
  have hMpos : 0 < M := by dsimp only [M]; omega
  let α : Fin (a * b) → ℤ := fun p =>
    let ⟨i, j⟩ := finProdFinEquiv.symm p
    M * (i.val : ℤ) - (j.val : ℤ)
  let β : Fin (b * c) → ℤ := fun q =>
    let ⟨j, k⟩ := finProdFinEquiv.symm q
    (j.val : ℤ) + M * M * (k.val : ℤ)
  let γ : Fin (c * a) → ℤ := fun r =>
    let ⟨k, i⟩ := finProdFinEquiv.symm r
    (0 : ℤ) - M * M * (k.val : ℤ) - M * (i.val : ℤ)
  refine ⟨α, β, γ, ?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ h
    dsimp only [α] at h
    rcases hp₁ : finProdFinEquiv.symm p₁ with ⟨i₁, j₁⟩
    rcases hp₂ : finProdFinEquiv.symm p₂ with ⟨i₂, j₂⟩
    rw [hp₁, hp₂] at h
    dsimp only at h
    have hj₁ : (j₁.val : ℤ) < M := (Int.ofNat_lt.mpr j₁.isLt).trans hMb
    have hj₂ : (j₂.val : ℤ) < M := (Int.ofNat_lt.mpr j₂.isLt).trans hMb
    have hdiff : M * ((i₁.val : ℤ) - (i₂.val : ℤ)) = (j₁.val : ℤ) - (j₂.val : ℤ) := by linarith
    have hi : (i₁.val : ℤ) = (i₂.val : ℤ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (i₁.val : ℤ) - (i₂.val : ℤ) ≤ -1 := by omega
        have : M * ((i₁.val : ℤ) - (i₂.val : ℤ)) ≤ -M := by nlinarith
        omega
      · have : 1 ≤ (i₁.val : ℤ) - (i₂.val : ℤ) := by omega
        have : M ≤ M * ((i₁.val : ℤ) - (i₂.val : ℤ)) := by nlinarith
        omega
    have hj : (j₁.val : ℤ) = (j₂.val : ℤ) := by nlinarith
    exact finProdFinEquiv.symm.injective
      (by rw [hp₁, hp₂]; exact Prod.ext (Fin.ext (Int.ofNat.inj hi)) (Fin.ext (Int.ofNat.inj hj)))
  · intro q₁ q₂ h
    dsimp only [β] at h
    rcases hq₁ : finProdFinEquiv.symm q₁ with ⟨j₁, k₁⟩
    rcases hq₂ : finProdFinEquiv.symm q₂ with ⟨j₂, k₂⟩
    rw [hq₁, hq₂] at h
    dsimp only at h
    have hj₁ : (j₁.val : ℤ) < M * M := by
      have : (j₁.val : ℤ) < M := (Int.ofNat_lt.mpr j₁.isLt).trans hMb
      nlinarith
    have hj₂ : (j₂.val : ℤ) < M * M := by
      have : (j₂.val : ℤ) < M := (Int.ofNat_lt.mpr j₂.isLt).trans hMb
      nlinarith
    have hdiff : (M * M) * ((k₁.val : ℤ) - (k₂.val : ℤ)) = (j₂.val : ℤ) - (j₁.val : ℤ) := by
      linarith
    have hk : (k₁.val : ℤ) = (k₂.val : ℤ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁.val : ℤ) - (k₂.val : ℤ) ≤ -1 := by omega
        have : (M * M) * ((k₁.val : ℤ) - (k₂.val : ℤ)) ≤ -(M * M) := by nlinarith
        omega
      · have : 1 ≤ (k₁.val : ℤ) - (k₂.val : ℤ) := by omega
        have : M * M ≤ (M * M) * ((k₁.val : ℤ) - (k₂.val : ℤ)) := by nlinarith
        omega
    have hj : (j₁.val : ℤ) = (j₂.val : ℤ) := by nlinarith
    exact finProdFinEquiv.symm.injective
      (by rw [hq₁, hq₂]; exact Prod.ext (Fin.ext (Int.ofNat.inj hj)) (Fin.ext (Int.ofNat.inj hk)))
  · intro r₁ r₂ h
    dsimp only [γ] at h
    rcases hr₁ : finProdFinEquiv.symm r₁ with ⟨k₁, i₁⟩
    rcases hr₂ : finProdFinEquiv.symm r₂ with ⟨k₂, i₂⟩
    rw [hr₁, hr₂] at h
    dsimp only at h
    have hi₁ : (i₁.val : ℤ) < M := (Int.ofNat_lt.mpr i₁.isLt).trans hMa
    have hi₂ : (i₂.val : ℤ) < M := (Int.ofNat_lt.mpr i₂.isLt).trans hMa
    have hmul : M * (M * ((k₁.val : ℤ) - (k₂.val : ℤ)) + ((i₁.val : ℤ) - (i₂.val : ℤ))) = 0 := by
      linarith
    have hcancel : M * ((k₁.val : ℤ) - (k₂.val : ℤ)) + ((i₁.val : ℤ) - (i₂.val : ℤ)) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hMpos)
    have hk : (k₁.val : ℤ) = (k₂.val : ℤ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁.val : ℤ) - (k₂.val : ℤ) ≤ -1 := by omega
        have : M * ((k₁.val : ℤ) - (k₂.val : ℤ)) ≤ -M := by nlinarith
        omega
      · have : 1 ≤ (k₁.val : ℤ) - (k₂.val : ℤ) := by omega
        have : M ≤ M * ((k₁.val : ℤ) - (k₂.val : ℤ)) := by nlinarith
        omega
    have hi : (i₁.val : ℤ) = (i₂.val : ℤ) := by nlinarith
    exact finProdFinEquiv.symm.injective
      (by rw [hr₁, hr₂]; exact Prod.ext (Fin.ext (Int.ofNat.inj hk)) (Fin.ext (Int.ofNat.inj hi)))
  · rintro ⟨p, q, r⟩ hx
    rw [mem_support_iff] at hx
    dsimp only [α, β, γ]
    rcases hp : finProdFinEquiv.symm p with ⟨i, j⟩
    rcases hq : finProdFinEquiv.symm q with ⟨j', k⟩
    rcases hr : finProdFinEquiv.symm r with ⟨k', i'⟩
    have hcond : j = j' ∧ k = k' ∧ i' = i := by
      by_contra hn
      apply hx
      dsimp only [matMulTensor]
      rw [hp, hq, hr]
      exact ite_eq_right hn
    rcases hcond with ⟨rfl, rfl, rfl⟩
    ring

theorem isOblique_matMulTensor (a b c : ℕ) : (⟨a, b, c⟩ₘ : Tensor3 K).IsOblique :=
  (isTight_matMulTensor a b c).isOblique

end ObliqueAndTight

section SupportFunctionals

/-! ### Shannon Entropy and Support Functionals -/

/-- Binary Shannon entropy `H(p) = - ∑ x, p(x) log₂ p(x)` (with `0 log₂ 0 = 0`). -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ x : α, p x * Real.logb 2 (p x)

theorem shannonEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun x _ => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
    have hle1 : p x ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun y _ => hp y) (Finset.mem_univ x)
    have hlog : Real.logb 2 (p x) ≤ 0 := by
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_le_logb_of_le (by norm_num) hpos hle1
    exact mul_nonpos_of_nonneg_of_nonpos (hp x) hlog

/-- Maximum-entropy bound: `H(p) ≤ log₂ |α|` for any probability distribution `p` on `α`. -/
theorem shannonEntropy_le_logb_card {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    shannonEntropy p ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ∑ x : α, p x = 0 := Fintype.sum_empty p
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold shannonEntropy
  simp only [Real.logb, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, ← neg_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hlog2.le)
  have hterm : ∀ x : α, -(p x * Real.log (p x)) - p x * Real.log (Fintype.card α : ℝ) ≤
      (Fintype.card α : ℝ)⁻¹ - p x := by
    intro x
    by_cases hx : p x = 0
    · simp [hx, inv_nonneg.mpr hcard_pos.le]
    · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
      have harg_pos : 0 < (p x * (Fintype.card α : ℝ))⁻¹ :=
        inv_pos.mpr (mul_pos hpos hcard_pos)
      have hlog_le := Real.log_le_sub_one_of_pos harg_pos
      have hmul := mul_le_mul_of_nonneg_left hlog_le hpos.le
      have h1 : p x * Real.log (p x * (Fintype.card α : ℝ))⁻¹ =
          -(p x * Real.log (p x)) - p x * Real.log (Fintype.card α : ℝ) := by
        rw [Real.log_inv, Real.log_mul hpos.ne' hcard_pos.ne']
        ring
      have h2 : p x * ((p x * (Fintype.card α : ℝ))⁻¹ - 1) = (Fintype.card α : ℝ)⁻¹ - p x := by
        field_simp [hpos.ne', hcard_pos.ne']
      linarith
  have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne', sub_self]
    at hsum_le
  linarith

/-- Binary Shannon entropy of the uniform distribution on `Fin r` (`r > 0`) is `log₂ r`. -/
theorem shannonEntropy_uniform {r : ℕ} (hr : 0 < r) :
    shannonEntropy (fun _ : Fin r => (r : ℝ)⁻¹) = Real.logb 2 (r : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  unfold shannonEntropy
  simp only [Real.logb_inv, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrpos.ne',
    one_mul]

/-- The 2-simplex `Δ₂ = { θ ∈ ℝ³ | θᵢ ≥ 0, θ₀ + θ₁ + θ₂ = 1 }`. -/
def Simplex3 : Type :=
  { θ : Fin 3 → ℝ // (∀ i, 0 ≤ θ i) ∧ θ 0 + θ 1 + θ 2 = 1 }

/-- A probability distribution supported on `support T`. -/
structure SupportDist {K : Type*} [CommSemiring K] (T : Tensor3 K) where
  prob : Fin T.dim₁ × Fin T.dim₂ × Fin T.dim₃ → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x, prob x = 1
  mem_support : ∀ x, prob x ≠ 0 → x ∈ T.support

namespace SupportDist

variable {K : Type*} [CommSemiring K] {T : Tensor3 K}

/-- First marginal distribution `P₁(i) = ∑_{j, k} P(i, j, k)`. -/
def marginal₁ (P : SupportDist T) : Fin T.dim₁ → ℝ :=
  fun i => ∑ j : Fin T.dim₂, ∑ k : Fin T.dim₃, P.prob (i, j, k)

/-- Second marginal distribution `P₂(j) = ∑_{i, k} P(i, j, k)`. -/
def marginal₂ (P : SupportDist T) : Fin T.dim₂ → ℝ :=
  fun j => ∑ i : Fin T.dim₁, ∑ k : Fin T.dim₃, P.prob (i, j, k)

/-- Third marginal distribution `P₃(k) = ∑_{i, j} P(i, j, k)`. -/
def marginal₃ (P : SupportDist T) : Fin T.dim₃ → ℝ :=
  fun k => ∑ i : Fin T.dim₁, ∑ j : Fin T.dim₂, P.prob (i, j, k)

theorem marginal₁_nonneg (P : SupportDist T) (i : Fin T.dim₁) : 0 ≤ P.marginal₁ i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => P.nonneg _

theorem marginal₂_nonneg (P : SupportDist T) (j : Fin T.dim₂) : 0 ≤ P.marginal₂ j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => P.nonneg _

theorem marginal₃_nonneg (P : SupportDist T) (k : Fin T.dim₃) : 0 ≤ P.marginal₃ k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => P.nonneg _

theorem sum_marginal₁ (P : SupportDist T) : ∑ i, P.marginal₁ i = 1 := by
  unfold marginal₁
  rw [← P.sum_eq_one]
  simp only [Fintype.sum_prod_type]

theorem sum_marginal₂ (P : SupportDist T) : ∑ j, P.marginal₂ j = 1 := by
  unfold marginal₂
  rw [← P.sum_eq_one]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem sum_marginal₃ (P : SupportDist T) : ∑ k, P.marginal₃ k = 1 := by
  unfold marginal₃
  rw [← P.sum_eq_one]
  simp only [Fintype.sum_prod_type]
  calc
    ∑ k, ∑ i, ∑ j, P.prob (i, j, k)
      = ∑ i, ∑ k, ∑ j, P.prob (i, j, k) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, P.prob (i, j, k) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Weighted marginal entropy `H_θ(P) = θ₀ H(P₁) + θ₁ H(P₂) + θ₂ H(P₃)`. -/
noncomputable def weightedEntropy (θ : Simplex3) (P : SupportDist T) : ℝ :=
  θ.1 0 * shannonEntropy P.marginal₁ +
  θ.1 1 * shannonEntropy P.marginal₂ +
  θ.1 2 * shannonEntropy P.marginal₃

end SupportDist

variable {K : Type*} [Field K]

/-- Fixed-basis support functional `ρ_θ(T) = sup_{P on supp(T)} 2^{H_θ(P)}`.
(Returns `0` when `T = 0`, since `sSup ∅ = 0` in `ℝ`.) -/
noncomputable def basisSupportFunctional (θ : Simplex3) (T : Tensor3 K) : ℝ :=
  sSup { x : ℝ | ∃ P : SupportDist T, x = (2 : ℝ) ^ P.weightedEntropy θ }

/-- Strassen's lower support functional `ζ_θ(T)`:
infimum of `ρ_θ((A ⊗ B ⊗ C)·T)` over invertible local basis changes `(A, B, C)`. -/
noncomputable def lowerSupportFunctional (θ : Simplex3) (T : Tensor3 K) : ℝ :=
  sInf { x : ℝ |
    ∃ (A : (Matrix (Fin T.dim₁) (Fin T.dim₁) K)ˣ)
      (B : (Matrix (Fin T.dim₂) (Fin T.dim₂) K)ˣ)
      (C : (Matrix (Fin T.dim₃) (Fin T.dim₃) K)ˣ),
      x = basisSupportFunctional θ (T.act A.val B.val C.val) }

/-- Strassen's upper support functional `ζ^θ(T)`:
infimum of `ρ_θ(S)` over all tensors `S` restricting to `T`. -/
noncomputable def upperSupportFunctional (θ : Simplex3) (T : Tensor3 K) : ℝ :=
  sInf { x : ℝ | ∃ S : Tensor3 K, T ≤ S ∧ x = basisSupportFunctional θ S }

/-- On every unit tensor `⟨r⟩ₜ` and every simplex point `θ ∈ Δ₂`, the basis support functional
evaluates to `r`. -/
theorem basisSupportFunctional_unitTensor (θ : Simplex3) (r : ℕ) :
    basisSupportFunctional θ (⟨r⟩ₜ : Tensor3 K) = (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · unfold basisSupportFunctional
    have hempty : { x : ℝ | ∃ P : SupportDist (⟨0⟩ₜ : Tensor3 K),
        x = (2 : ℝ) ^ P.weightedEntropy θ } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro P _
      have h0 : ∑ y : Fin 0 × Fin 0 × Fin 0, P.prob y = 0 := Finset.sum_empty
      linarith [P.sum_eq_one]
    simp [hempty]
  · have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    let Punif : SupportDist (⟨r⟩ₜ : Tensor3 K) :=
      { prob := fun x => if x.1 = x.2.1 ∧ x.2.1 = x.2.2 then (r : ℝ)⁻¹ else 0
        nonneg := fun x => by split_ifs <;> positivity
        sum_eq_one := by
          simp only [Fintype.sum_prod_type]
          have hinner : ∀ i : Fin r,
              (∑ j : Fin r, ∑ k : Fin r, if i = j ∧ j = k then (r : ℝ)⁻¹ else 0) = (r : ℝ)⁻¹ := by
            intro i
            rw [Fintype.sum_eq_single i (fun j hj => by simp [Ne.symm hj])]
            rw [Fintype.sum_eq_single i (fun k hk => by simp [Ne.symm hk])]
            simp
          simp_rw [hinner]
          simp [hrpos.ne']
        mem_support := by
          rintro ⟨i, j, k⟩ hne
          rw [mem_support_iff]
          by_cases h : i = j ∧ j = k
          · simp [h]
          · exfalso; exact hne (by simp [h]) }
    have hPunif_m1 : Punif.marginal₁ = fun _ : Fin r => (r : ℝ)⁻¹ := by
      ext i
      dsimp only [SupportDist.marginal₁, Punif]
      rw [Fintype.sum_eq_single i (fun j hj => by simp [Ne.symm hj])]
      rw [Fintype.sum_eq_single i (fun k hk => by simp [Ne.symm hk])]
      simp
    have hPunif_m2 : Punif.marginal₂ = fun _ : Fin r => (r : ℝ)⁻¹ := by
      ext j
      dsimp only [SupportDist.marginal₂, Punif]
      rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
      rw [Fintype.sum_eq_single j (fun k hk => by simp [Ne.symm hk])]
      simp
    have hPunif_m3 : Punif.marginal₃ = fun _ : Fin r => (r : ℝ)⁻¹ := by
      ext k
      dsimp only [SupportDist.marginal₃, Punif]
      rw [Fintype.sum_eq_single k (fun i hi => by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hn : ¬(i = j ∧ j = k) := fun ⟨h1, h2⟩ => hi (h1.trans h2)
        simp [hn])]
      rw [Fintype.sum_eq_single k (fun j hj => by simp [hj])]
      simp
    have hPunif_val : (2 : ℝ) ^ Punif.weightedEntropy θ = (r : ℝ) := by
      rw [SupportDist.weightedEntropy, hPunif_m1, hPunif_m2, hPunif_m3,
        shannonEntropy_uniform hr]
      have hsum : θ.1 0 * Real.logb 2 (r : ℝ) + θ.1 1 * Real.logb 2 (r : ℝ) +
          θ.1 2 * Real.logb 2 (r : ℝ) = Real.logb 2 (r : ℝ) := by
        have hθ := θ.2.2
        calc
          _ = (θ.1 0 + θ.1 1 + θ.1 2) * Real.logb 2 (r : ℝ) := by ring
          _ = Real.logb 2 (r : ℝ) := by rw [hθ, one_mul]
      rw [hsum, Real.rpow_logb (by norm_num) (by norm_num) hrpos]
    have hub : ∀ P : SupportDist (⟨r⟩ₜ : Tensor3 K), (2 : ℝ) ^ P.weightedEntropy θ ≤ (r : ℝ) := by
      intro P
      have h1 : shannonEntropy P.marginal₁ ≤ Real.logb 2 (r : ℝ) := by
        simpa using shannonEntropy_le_logb_card P.marginal₁_nonneg P.sum_marginal₁
      have h2 : shannonEntropy P.marginal₂ ≤ Real.logb 2 (r : ℝ) := by
        simpa using shannonEntropy_le_logb_card P.marginal₂_nonneg P.sum_marginal₂
      have h3 : shannonEntropy P.marginal₃ ≤ Real.logb 2 (r : ℝ) := by
        simpa using shannonEntropy_le_logb_card P.marginal₃_nonneg P.sum_marginal₃
      have hw : P.weightedEntropy θ ≤ Real.logb 2 (r : ℝ) := by
        unfold SupportDist.weightedEntropy
        have hθ0 := θ.2.1 0
        have hθ1 := θ.2.1 1
        have hθ2 := θ.2.1 2
        have hθs := θ.2.2
        calc
          θ.1 0 * shannonEntropy P.marginal₁ + θ.1 1 * shannonEntropy P.marginal₂ +
              θ.1 2 * shannonEntropy P.marginal₃
            ≤ θ.1 0 * Real.logb 2 (r : ℝ) + θ.1 1 * Real.logb 2 (r : ℝ) +
                θ.1 2 * Real.logb 2 (r : ℝ) := by
              gcongr
          _ = (θ.1 0 + θ.1 1 + θ.1 2) * Real.logb 2 (r : ℝ) := by ring
          _ = Real.logb 2 (r : ℝ) := by rw [hθs, one_mul]
      calc
        (2 : ℝ) ^ P.weightedEntropy θ
          ≤ (2 : ℝ) ^ Real.logb 2 (r : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hw
        _ = (r : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hrpos
    unfold basisSupportFunctional
    apply le_antisymm
    · refine csSup_le ⟨(r : ℝ), Punif, hPunif_val.symm⟩ ?_
      rintro _ ⟨P, rfl⟩
      exact hub P
    · refine le_csSup ⟨(r : ℝ), ?_⟩ ⟨Punif, hPunif_val.symm⟩
      rintro _ ⟨P, rfl⟩
      exact hub P

end SupportFunctionals

end Tensor3

end TensorSpectrum
