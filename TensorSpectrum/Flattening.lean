module

public import TensorSpectrum.Basic
public import TensorSpectrum.MatrixRank

/-!
# Tensor Flattenings and Flattening Ranks

This file defines the three matricizations (flattenings) of a 3-tensor `T : Tensor3 K`:
- `flatten₁ T : Matrix (Fin T.dim₁) (Fin T.dim₂ × Fin T.dim₃) K`
- `flatten₂ T : Matrix (Fin T.dim₂) (Fin T.dim₁ × Fin T.dim₃) K`
- `flatten₃ T : Matrix (Fin T.dim₃) (Fin T.dim₁ × Fin T.dim₂) K`

and their ranks `flattenRank₁`, `flattenRank₂`, `flattenRank₃ : Tensor3 K → ℕ`.

We prove that over any field `K`, all three flattening ranks are:
- monotone under restriction (`S ≤ T → flattenRankᵢ S ≤ flattenRankᵢ T`),
- additive under direct sum (`flattenRankᵢ (T ⊕ₜ S) = flattenRankᵢ T + flattenRankᵢ S`),
- multiplicative under Kronecker product (`flattenRankᵢ (T ⊠ₜ S) = flattenRankᵢ T * flattenRankᵢ S`),
- normalized on unit tensors (`flattenRankᵢ ⟨r⟩ₜ = r`).

We also derive fundamental structural consequences:
- `unitTensor_le_unitTensor_iff`: `⟨r⟩ₜ ≤ ⟨s⟩ₜ ↔ r ≤ s`.
- `le_dim₁_of_unitTensor_le`: `⟨r⟩ₜ ≤ T → r ≤ T.dim₁`.
- `le_unitTensor_one_of_flattenRanks_le_one`: if `flattenRank₁ T ≤ 1` and `flattenRank₂ T ≤ 1`,
  then `T ≤ ⟨1⟩ₜ`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators TensorSpectrum

namespace TensorSpectrum

namespace Tensor3

section Defs

variable {K : Type*}

/-- Mode-1 flattening of `T`: a `dim₁ × (dim₂ · dim₃)` matrix. -/
def flatten₁ (T : Tensor3 K) : Matrix (Fin T.dim₁) (Fin T.dim₂ × Fin T.dim₃) K :=
  fun i jk => T.entry i jk.1 jk.2

/-- Mode-2 flattening of `T`: a `dim₂ × (dim₁ · dim₃)` matrix. -/
def flatten₂ (T : Tensor3 K) : Matrix (Fin T.dim₂) (Fin T.dim₁ × Fin T.dim₃) K :=
  fun j ik => T.entry ik.1 j ik.2

/-- Mode-3 flattening of `T`: a `dim₃ × (dim₁ · dim₂)` matrix. -/
def flatten₃ (T : Tensor3 K) : Matrix (Fin T.dim₃) (Fin T.dim₁ × Fin T.dim₂) K :=
  fun k ij => T.entry ij.1 ij.2 k

/-- Mode-1 flattening rank of `T`. -/
noncomputable def flattenRank₁ [CommSemiring K] (T : Tensor3 K) : ℕ :=
  (flatten₁ T).rank

/-- Mode-2 flattening rank of `T`. -/
noncomputable def flattenRank₂ [CommSemiring K] (T : Tensor3 K) : ℕ :=
  (flatten₂ T).rank

/-- Mode-3 flattening rank of `T`. -/
noncomputable def flattenRank₃ [CommSemiring K] (T : Tensor3 K) : ℕ :=
  (flatten₃ T).rank

theorem flatten₁_cycle_eq (T : Tensor3 K) :
    flatten₁ T.cycle = (flatten₂ T).reindex (Equiv.refl _) (Equiv.prodComm _ _) := by
  ext j ⟨k, i⟩
  rfl

theorem flatten₁_cycle_cycle_eq (T : Tensor3 K) :
    flatten₁ T.cycle.cycle = flatten₃ T := rfl

theorem flattenRank₂_eq_flattenRank₁_cycle [CommSemiring K] (T : Tensor3 K) :
    flattenRank₂ T = flattenRank₁ T.cycle := by
  rw [flattenRank₁, flatten₁_cycle_eq, Matrix.rank_reindex, flattenRank₂]

theorem flattenRank₃_eq_flattenRank₁_cycle_cycle [CommSemiring K] (T : Tensor3 K) :
    flattenRank₃ T = flattenRank₁ T.cycle.cycle := rfl

end Defs

section Helpers

/-- Reorder `(α₁ ⊕ α₂) × (β₁ ⊕ β₂)` into diagonal pairs `(α₁ × β₁) ⊕ (α₂ × β₂)` followed by
off-diagonal pairs `(α₁ × β₂) ⊕ (α₂ × β₁)`. -/
def sumProdDiagEquiv (α₁ α₂ β₁ β₂ : Type*) :
    (α₁ ⊕ α₂) × (β₁ ⊕ β₂) ≃ ((α₁ × β₁) ⊕ (α₂ × β₂)) ⊕ ((α₁ × β₂) ⊕ (α₂ × β₁)) where
  toFun
    | (Sum.inl a, Sum.inl b) => Sum.inl (Sum.inl (a, b))
    | (Sum.inr a, Sum.inr b) => Sum.inl (Sum.inr (a, b))
    | (Sum.inl a, Sum.inr b) => Sum.inr (Sum.inl (a, b))
    | (Sum.inr a, Sum.inl b) => Sum.inr (Sum.inr (a, b))
  invFun
    | Sum.inl (Sum.inl (a, b)) => (Sum.inl a, Sum.inl b)
    | Sum.inl (Sum.inr (a, b)) => (Sum.inr a, Sum.inr b)
    | Sum.inr (Sum.inl (a, b)) => (Sum.inl a, Sum.inr b)
    | Sum.inr (Sum.inr (a, b)) => (Sum.inr a, Sum.inl b)
  left_inv := by rintro ⟨a | a, b | b⟩ <;> rfl
  right_inv := by rintro ((⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩)) <;> rfl

/-- Partition `Fin r × Fin r` into the diagonal `Fin r` and the off-diagonal `{p // p.1 ≠ p.2}`. -/
def prodDiagEquiv (r : ℕ) :
    Fin r × Fin r ≃ Fin r ⊕ { p : Fin r × Fin r // p.1 ≠ p.2 } where
  toFun p := if h : p.1 = p.2 then Sum.inl p.1 else Sum.inr ⟨p, h⟩
  invFun
    | Sum.inl i => (i, i)
    | Sum.inr p => p.1
  left_inv p := by
    by_cases h : p.1 = p.2
    · simp only [h, ↓reduceDIte]; exact Prod.ext h.symm rfl
    · simp only [h, ↓reduceDIte]
  right_inv
    | Sum.inl i => by simp
    | Sum.inr ⟨p, hp⟩ => by simp [hp]

end Helpers

section FlattenRankProperties

variable {K : Type*} [Field K]

/-- Action formula for mode-1 flattening: `flatten₁ ((A ⊗ B ⊗ C)·T) = A * flatten₁ T * (B ⊗ₖ C)ᵀ`. -/
theorem flatten₁_act {a' b' c' : ℕ} (T : Tensor3 K)
    (A : Matrix (Fin a') (Fin T.dim₁) K)
    (B : Matrix (Fin b') (Fin T.dim₂) K)
    (C : Matrix (Fin c') (Fin T.dim₃) K) :
    flatten₁ (T.act A B C) = A * flatten₁ T * (B ⊗ₖ C)ᵀ := by
  ext i' ⟨j', k'⟩
  simp only [flatten₁, act, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Mode-1 flattening rank is monotone under restriction. -/
theorem flattenRank₁_mono {S T : Tensor3 K} (h : S ≤ T) :
    flattenRank₁ S ≤ flattenRank₁ T := by
  rcases h with ⟨A, B, C, hS⟩
  rw [← hS, flattenRank₁, flattenRank₁, flatten₁_act]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Mode-1 flattening rank is additive under direct sum. -/
theorem flattenRank₁_directSum (T S : Tensor3 K) :
    flattenRank₁ (T ⊕ₜ S) = flattenRank₁ T + flattenRank₁ S := by
  let eRow : Fin (T.dim₁ + S.dim₁) ≃ Fin T.dim₁ ⊕ Fin S.dim₁ := finSumFinEquiv.symm
  let eCol :
      Fin (T.dim₂ + S.dim₂) × Fin (T.dim₃ + S.dim₃) ≃
        ((Fin T.dim₂ × Fin T.dim₃) ⊕ (Fin S.dim₂ × Fin S.dim₃)) ⊕
          ((Fin T.dim₂ × Fin S.dim₃) ⊕ (Fin S.dim₂ × Fin T.dim₃)) :=
    (finSumFinEquiv.symm.prodCongr finSumFinEquiv.symm).trans (sumProdDiagEquiv _ _ _ _)
  have hmat :
      (flatten₁ (T ⊕ₜ S)).reindex eRow eCol =
        Matrix.fromCols
          (Matrix.fromBlocks (flatten₁ T) 0 0 (flatten₁ S))
          (0 : Matrix (Fin T.dim₁ ⊕ Fin S.dim₁)
            ((Fin T.dim₂ × Fin S.dim₃) ⊕ (Fin S.dim₂ × Fin T.dim₃)) K) := by
    ext (i | i) (((⟨j, k⟩ | ⟨j, k⟩) | (⟨j, k⟩ | ⟨j, k⟩))) <;>
      simp [eRow, eCol, sumProdDiagEquiv, flatten₁, directSum, Matrix.fromCols, Matrix.fromBlocks]
  rw [flattenRank₁, ← Matrix.rank_reindex eRow eCol, hmat, rank_fromCols_zero,
    rank_fromBlocks_zero₁₂_zero₂₁, flattenRank₁, flattenRank₁]

/-- Mode-1 flattening rank is multiplicative under Kronecker product. -/
theorem flattenRank₁_kron (T S : Tensor3 K) :
    flattenRank₁ (T ⊠ₜ S) = flattenRank₁ T * flattenRank₁ S := by
  let eRow : Fin (T.dim₁ * S.dim₁) ≃ Fin T.dim₁ × Fin S.dim₁ := finProdFinEquiv.symm
  let eCol :
      Fin (T.dim₂ * S.dim₂) × Fin (T.dim₃ * S.dim₃) ≃
        (Fin T.dim₂ × Fin T.dim₃) × (Fin S.dim₂ × Fin S.dim₃) :=
    (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
      (Equiv.prodProdProdComm _ _ _ _)
  have hmat :
      (flatten₁ (T ⊠ₜ S)).reindex eRow eCol = flatten₁ T ⊗ₖ flatten₁ S := by
    ext ⟨i₁, i₂⟩ ⟨⟨j₁, k₁⟩, ⟨j₂, k₂⟩⟩
    simp [eRow, eCol, flatten₁, kron]
  rw [flattenRank₁, ← Matrix.rank_reindex eRow eCol, hmat, rank_kronecker,
    flattenRank₁, flattenRank₁]

/-- Mode-1 flattening rank of the unit tensor `⟨r⟩ₜ` is `r`. -/
@[simp]
theorem flattenRank₁_unitTensor (r : ℕ) :
    flattenRank₁ (⟨r⟩ₜ : Tensor3 K) = r := by
  let eCol := prodDiagEquiv r
  have hmat :
      (flatten₁ (⟨r⟩ₜ : Tensor3 K)).reindex (Equiv.refl _) eCol =
        Matrix.fromCols (1 : Matrix (Fin r) (Fin r) K)
          (0 : Matrix (Fin r) { p : Fin r × Fin r // p.1 ≠ p.2 } K) := by
    ext i (j | ⟨⟨j, k⟩, hne⟩)
    · simp [eCol, prodDiagEquiv, flatten₁, Matrix.fromCols, Matrix.one_apply]
    · simp [eCol, prodDiagEquiv, flatten₁, Matrix.fromCols, hne]
  rw [flattenRank₁, ← Matrix.rank_reindex (Equiv.refl _) eCol, hmat, rank_fromCols_zero,
    Matrix.rank_one, Fintype.card_fin]

/-! ### Mode-2 and Mode-3 flattening rank properties (derived via `cycle`) -/

theorem flattenRank₂_mono {S T : Tensor3 K} (h : S ≤ T) :
    flattenRank₂ S ≤ flattenRank₂ T := by
  rw [flattenRank₂_eq_flattenRank₁_cycle, flattenRank₂_eq_flattenRank₁_cycle]
  exact flattenRank₁_mono (cycle_mono h)

theorem flattenRank₂_directSum (T S : Tensor3 K) :
    flattenRank₂ (T ⊕ₜ S) = flattenRank₂ T + flattenRank₂ S := by
  rw [flattenRank₂_eq_flattenRank₁_cycle, flattenRank₂_eq_flattenRank₁_cycle,
    flattenRank₂_eq_flattenRank₁_cycle, cycle_directSum, flattenRank₁_directSum]

theorem flattenRank₂_kron (T S : Tensor3 K) :
    flattenRank₂ (T ⊠ₜ S) = flattenRank₂ T * flattenRank₂ S := by
  rw [flattenRank₂_eq_flattenRank₁_cycle, flattenRank₂_eq_flattenRank₁_cycle,
    flattenRank₂_eq_flattenRank₁_cycle, cycle_kron, flattenRank₁_kron]

@[simp]
theorem flattenRank₂_unitTensor (r : ℕ) :
    flattenRank₂ (⟨r⟩ₜ : Tensor3 K) = r := by
  rw [flattenRank₂_eq_flattenRank₁_cycle, cycle_unitTensor, flattenRank₁_unitTensor]

theorem flattenRank₃_mono {S T : Tensor3 K} (h : S ≤ T) :
    flattenRank₃ S ≤ flattenRank₃ T := by
  rw [flattenRank₃_eq_flattenRank₁_cycle_cycle, flattenRank₃_eq_flattenRank₁_cycle_cycle]
  exact flattenRank₁_mono (cycle_mono (cycle_mono h))

theorem flattenRank₃_directSum (T S : Tensor3 K) :
    flattenRank₃ (T ⊕ₜ S) = flattenRank₃ T + flattenRank₃ S := by
  rw [flattenRank₃_eq_flattenRank₁_cycle_cycle, flattenRank₃_eq_flattenRank₁_cycle_cycle,
    flattenRank₃_eq_flattenRank₁_cycle_cycle, cycle_directSum, cycle_directSum,
    flattenRank₁_directSum]

theorem flattenRank₃_kron (T S : Tensor3 K) :
    flattenRank₃ (T ⊠ₜ S) = flattenRank₃ T * flattenRank₃ S := by
  rw [flattenRank₃_eq_flattenRank₁_cycle_cycle, flattenRank₃_eq_flattenRank₁_cycle_cycle,
    flattenRank₃_eq_flattenRank₁_cycle_cycle, cycle_kron, cycle_kron, flattenRank₁_kron]

@[simp]
theorem flattenRank₃_unitTensor (r : ℕ) :
    flattenRank₃ (⟨r⟩ₜ : Tensor3 K) = r := by
  rw [flattenRank₃_eq_flattenRank₁_cycle_cycle, cycle_unitTensor, cycle_unitTensor,
    flattenRank₁_unitTensor]

theorem flattenRank₁_tpow (T : Tensor3 K) (n : ℕ) :
    flattenRank₁ (T.tpow n) = (flattenRank₁ T) ^ n := by
  induction n with
  | zero => simp [tpow]
  | succ n ih => rw [tpow_succ, flattenRank₁_kron, ih, pow_succ]

theorem flattenRank₂_tpow (T : Tensor3 K) (n : ℕ) :
    flattenRank₂ (T.tpow n) = (flattenRank₂ T) ^ n := by
  induction n with
  | zero => simp [tpow]
  | succ n ih => rw [tpow_succ, flattenRank₂_kron, ih, pow_succ]

theorem flattenRank₃_tpow (T : Tensor3 K) (n : ℕ) :
    flattenRank₃ (T.tpow n) = (flattenRank₃ T) ^ n := by
  induction n with
  | zero => simp [tpow]
  | succ n ih => rw [tpow_succ, flattenRank₃_kron, ih, pow_succ]

/-! ### Dimension bounds and unit-tensor ordering -/

theorem flattenRank₁_le_dim₁ (T : Tensor3 K) : flattenRank₁ T ≤ T.dim₁ :=
  (Matrix.rank_le_card_height _).trans (Fintype.card_fin _).le

theorem flattenRank₂_le_dim₂ (T : Tensor3 K) : flattenRank₂ T ≤ T.dim₂ :=
  (Matrix.rank_le_card_height _).trans (Fintype.card_fin _).le

theorem flattenRank₃_le_dim₃ (T : Tensor3 K) : flattenRank₃ T ≤ T.dim₃ :=
  (Matrix.rank_le_card_height _).trans (Fintype.card_fin _).le

/-- Unit tensors are ordered identically to natural numbers: `⟨r⟩ₜ ≤ ⟨s⟩ₜ ↔ r ≤ s`. -/
theorem unitTensor_le_unitTensor_iff {r s : ℕ} :
    (⟨r⟩ₜ : Tensor3 K) ≤ ⟨s⟩ₜ ↔ r ≤ s := by
  refine ⟨fun h => ?_, unitTensor_le_of_le⟩
  have := flattenRank₁_mono h
  simpa using this

theorem le_flattenRank₁_of_unitTensor_le {r : ℕ} {T : Tensor3 K} (h : ⟨r⟩ₜ ≤ T) :
    r ≤ flattenRank₁ T := by
  simpa using flattenRank₁_mono h

theorem le_dim₁_of_unitTensor_le {r : ℕ} {T : Tensor3 K} (h : ⟨r⟩ₜ ≤ T) :
    r ≤ T.dim₁ :=
  (le_flattenRank₁_of_unitTensor_le h).trans (flattenRank₁_le_dim₁ T)

theorem le_dim₂_of_unitTensor_le {r : ℕ} {T : Tensor3 K} (h : ⟨r⟩ₜ ≤ T) :
    r ≤ T.dim₂ :=
  (by simpa using flattenRank₂_mono h : r ≤ flattenRank₂ T).trans (flattenRank₂_le_dim₂ T)

theorem le_dim₃_of_unitTensor_le {r : ℕ} {T : Tensor3 K} (h : ⟨r⟩ₜ ≤ T) :
    r ≤ T.dim₃ :=
  (by simpa using flattenRank₃_mono h : r ≤ flattenRank₃ T).trans (flattenRank₃_le_dim₃ T)

/-- A 3-tensor whose mode-1 and mode-2 flattening ranks are both `≤ 1` has rank `≤ 1`
(i.e. restricts from `⟨1⟩ₜ`). -/
theorem le_unitTensor_one_of_flattenRanks_le_one {T : Tensor3 K}
    (h₁ : flattenRank₁ T ≤ 1) (h₂ : flattenRank₂ T ≤ 1) :
    T ≤ ⟨1⟩ₜ := by
  by_cases hz : ∀ i j k, T.entry i j k = 0
  · exact ((le_unitTensor_zero_iff T).mpr hz).trans (unitTensor_le_of_le (Nat.zero_le 1))
  · push Not at hz
    rcases hz with ⟨i₀, j₀, k₀, hne⟩
    have hrow₁ : ∀ i : Fin T.dim₁, ∃ a : K, a • (flatten₁ T).row i₀ = (flatten₁ T).row i := by
      let S₁ := Submodule.span K (Set.range (flatten₁ T).row)
      have hfin₁ : Module.finrank K S₁ ≤ 1 := by
        rwa [← Matrix.rank_eq_finrank_span_row]
      have hne_r : (flatten₁ T).row i₀ ≠ 0 := by
        intro h0
        have := congrFun h0 (j₀, k₀)
        exact hne this
      have hsub : Submodule.span K {(flatten₁ T).row i₀} ≤ S₁ :=
        Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i₀, rfl⟩)
      have hfin_span : Module.finrank K (Submodule.span K {(flatten₁ T).row i₀}) = 1 :=
        finrank_span_singleton hne_r
      have heq : Submodule.span K {(flatten₁ T).row i₀} = S₁ :=
        Submodule.eq_of_le_of_finrank_le hsub (hfin₁.trans hfin_span.ge)
      intro i
      have hmem : (flatten₁ T).row i ∈ Submodule.span K {(flatten₁ T).row i₀} := by
        rw [heq]; exact Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.mem_span_singleton.mp hmem
    have hrow₂ : ∀ j : Fin T.dim₂, ∃ b : K, b • (flatten₂ T).row j₀ = (flatten₂ T).row j := by
      let S₂ := Submodule.span K (Set.range (flatten₂ T).row)
      have hfin₂ : Module.finrank K S₂ ≤ 1 := by
        rwa [← Matrix.rank_eq_finrank_span_row]
      have hne_r : (flatten₂ T).row j₀ ≠ 0 := by
        intro h0
        have := congrFun h0 (i₀, k₀)
        exact hne this
      have hsub : Submodule.span K {(flatten₂ T).row j₀} ≤ S₂ :=
        Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨j₀, rfl⟩)
      have hfin_span : Module.finrank K (Submodule.span K {(flatten₂ T).row j₀}) = 1 :=
        finrank_span_singleton hne_r
      have heq : Submodule.span K {(flatten₂ T).row j₀} = S₂ :=
        Submodule.eq_of_le_of_finrank_le hsub (hfin₂.trans hfin_span.ge)
      intro j
      have hmem : (flatten₂ T).row j ∈ Submodule.span K {(flatten₂ T).row j₀} := by
        rw [heq]; exact Submodule.subset_span ⟨j, rfl⟩
      exact Submodule.mem_span_singleton.mp hmem
    choose a ha using hrow₁
    choose b hb using hrow₂
    let A : Matrix (Fin T.dim₁) (Fin 1) K := fun i _ => a i
    let B : Matrix (Fin T.dim₂) (Fin 1) K := fun j _ => b j
    let C : Matrix (Fin T.dim₃) (Fin 1) K := fun k _ => T.entry i₀ j₀ k
    refine ⟨A, B, C, ?_⟩
    refine ext_mk fun i j k => ?_
    dsimp only [act, unitTensor, A, B, C]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, and_self, ↓reduceIte,
      mul_one]
    have h1 := congrFun (ha i) (j, k)
    have h2 := congrFun (hb j) (i₀, k)
    simp only [Matrix.row_apply, Pi.smul_apply, smul_eq_mul, flatten₁, flatten₂] at h1 h2
    rw [← h1, ← h2]
    ring

end FlattenRankProperties

end Tensor3

end TensorSpectrum
