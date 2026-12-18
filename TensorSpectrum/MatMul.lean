module

public import TensorSpectrum.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Matrix Multiplication Tensors and Distinctness of Flattening Spectral Points

This file defines the rectangular matrix multiplication tensor `matMulTensor a b c` (`⟨a, b, c⟩ₘ`)
representing multiplication of an `a × b` matrix by a `b × c` matrix:
`⟨a, b, c⟩ₘ = ∑_{i < a, j < b, k < c} e_{i,j} ⊗ e_{j,k} ⊗ e_{k,i}`.

## Main Results
- `matMulTensor_cycle`: `(⟨a, b, c⟩ₘ).cycle = ⟨b, c, a⟩ₘ`.
- `matMulTensor_kron`: `⟨a₁, b₁, c₁⟩ₘ ⊠ₜ ⟨a₂, b₂, c₂⟩ₘ ≅ₜ ⟨a₁ * a₂, b₁ * b₂, c₁ * c₂⟩ₘ`.
- `flattenRank₁_matMulTensor`, `flattenRank₂_matMulTensor`, `flattenRank₃_matMulTensor`:
  for positive dimensions, the flattening ranks of `⟨a, b, c⟩ₘ` are `a * b`, `b * c`, `c * a`.
- `flattenRank₁_matMulTensor_sq`, `flattenRank₂_matMulTensor_sq`, `flattenRank₃_matMulTensor_sq`:
  for every `n : ℕ`, all three flattening ranks of `⟨n, n, n⟩ₘ` equal `n ^ 2`.
- `tensorRank_matMulTensor_le`: naive matrix multiplication gives `R(⟨a, b, c⟩ₘ) ≤ a * b * c`.
- `two_le_omega` and `omega_le_three`: the matrix multiplication exponent `ω(K)` satisfies
  `2 ≤ ω(K) ≤ 3`.
- `flattenSpectralPoint_pairwise_ne`: the three flattening spectral points
  `flattenSpectralPoint₁`, `flattenSpectralPoint₂`, `flattenSpectralPoint₃` are pairwise distinct.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators TensorSpectrum

namespace TensorSpectrum

namespace Tensor3

section Defs

variable {K : Type*} [CommSemiring K]

/-- The rectangular matrix multiplication tensor `⟨a, b, c⟩ₘ` of shape `(a*b, b*c, c*a)`:
`∑_{i < a, j < b, k < c} e_{(i,j)} ⊗ e_{(j,k)} ⊗ e_{(k,i)}`. -/
@[reducible]
def matMulTensor (a b c : ℕ) : Tensor3 K where
  dim₁ := a * b
  dim₂ := b * c
  dim₃ := c * a
  entry p q r :=
    if (finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm q).1 ∧
       (finProdFinEquiv.symm q).2 = (finProdFinEquiv.symm r).1 ∧
       (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm p).1
    then 1 else 0

scoped[TensorSpectrum] notation "⟨" a ", " b ", " c "⟩ₘ" => Tensor3.matMulTensor a b c

@[simp]
theorem matMulTensor_entry_pair (a b c : ℕ)
    (i : Fin a) (j : Fin b) (j' : Fin b) (k : Fin c) (k' : Fin c) (i' : Fin a) :
    (⟨a, b, c⟩ₘ : Tensor3 K).entry (finProdFinEquiv (i, j)) (finProdFinEquiv (j', k))
      (finProdFinEquiv (k', i')) = if j = j' ∧ k = k' ∧ i' = i then 1 else 0 := by
  simp

theorem matMulTensor_cycle (a b c : ℕ) :
    (⟨a, b, c⟩ₘ : Tensor3 K).cycle = ⟨b, c, a⟩ₘ := by
  refine ext_mk fun q r p => ?_
  dsimp only [cycle, matMulTensor]
  have hiff :
      ((finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm q).1 ∧
        (finProdFinEquiv.symm q).2 = (finProdFinEquiv.symm r).1 ∧
        (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm p).1) ↔
      ((finProdFinEquiv.symm q).2 = (finProdFinEquiv.symm r).1 ∧
        (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm p).1 ∧
        (finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm q).1) := by
    tauto
  by_cases h : (finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm q).1 ∧
      (finProdFinEquiv.symm q).2 = (finProdFinEquiv.symm r).1 ∧
      (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm p).1
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

/-- The Kronecker product of two matrix multiplication tensors is restriction-equivalent to
the matrix multiplication tensor with multiplied dimensions:
`⟨a₁, b₁, c₁⟩ₘ ⊠ₜ ⟨a₂, b₂, c₂⟩ₘ ≅ₜ ⟨a₁ * a₂, b₁ * b₂, c₁ * c₂⟩ₘ`. -/
theorem matMulTensor_kron (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    (⟨a₁, b₁, c₁⟩ₘ : Tensor3 K) ⊠ₜ ⟨a₂, b₂, c₂⟩ₘ ≅ₜ ⟨a₁ * a₂, b₁ * b₂, c₁ * c₂⟩ₘ := by
  let reidx (u₁ v₁ u₂ v₂ : ℕ) : Fin (u₁ * v₁ * (u₂ * v₂)) ≃ Fin (u₁ * u₂ * (v₁ * v₂)) :=
    finProdFinEquiv.symm.trans
      ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
        ((Equiv.prodProdProdComm _ _ _ _).trans
          ((finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  refine equiv_of_equiv (reidx a₁ b₁ a₂ b₂) (reidx b₁ c₁ b₂ c₂) (reidx c₁ a₁ c₂ a₂) fun p q r => ?_
  dsimp only [reidx, Equiv.trans_apply]
  simp only [Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  rcases hp : finProdFinEquiv.symm p with ⟨p₁, p₂⟩
  rcases hq : finProdFinEquiv.symm q with ⟨q₁, q₂⟩
  rcases hr : finProdFinEquiv.symm r with ⟨r₁, r₂⟩
  rcases hp₁ : finProdFinEquiv.symm p₁ with ⟨i₁, j₁⟩
  rcases hp₂ : finProdFinEquiv.symm p₂ with ⟨i₂, j₂⟩
  rcases hq₁ : finProdFinEquiv.symm q₁ with ⟨j₁', k₁⟩
  rcases hq₂ : finProdFinEquiv.symm q₂ with ⟨j₂', k₂⟩
  rcases hr₁ : finProdFinEquiv.symm r₁ with ⟨k₁', i₁'⟩
  rcases hr₂ : finProdFinEquiv.symm r₂ with ⟨k₂', i₂'⟩
  simp only [Prod.map_apply, Equiv.prodProdProdComm_apply, hp₁, hp₂, hq₁, hq₂, hr₁, hr₂]
  have hiff :
      ((j₁ = j₁' ∧ k₁ = k₁' ∧ i₁' = i₁) ∧ (j₂ = j₂' ∧ k₂ = k₂' ∧ i₂' = i₂)) ↔
      (finProdFinEquiv (j₁, j₂) = finProdFinEquiv (j₁', j₂') ∧
        finProdFinEquiv (k₁, k₂) = finProdFinEquiv (k₁', k₂') ∧
        finProdFinEquiv (i₁', i₂') = finProdFinEquiv (i₁, i₂)) := by
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    tauto
  by_cases h1 : j₁ = j₁' ∧ k₁ = k₁' ∧ i₁' = i₁
  · by_cases h2 : j₂ = j₂' ∧ k₂ = k₂' ∧ i₂' = i₂
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩), mul_one]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hc => h2 (hiff.mpr hc).2), mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun hc => h1 (hiff.mpr hc).1), zero_mul]

theorem matMulTensor_tpow (a b c n : ℕ) :
    (⟨a, b, c⟩ₘ : Tensor3 K).tpow n ≅ₜ ⟨a ^ n, b ^ n, c ^ n⟩ₘ := by
  induction n with
  | zero =>
    simp only [tpow_zero, pow_zero]
    let e : Fin 1 ≃ Fin (1 * 1) := finCongr (by norm_num)
    refine equiv_of_equiv e e e fun i j k => ?_
    have hi : i = j := Subsingleton.elim _ _
    have hj : j = k := Subsingleton.elim _ _
    have h1 : (finProdFinEquiv.symm (e i)).2 = (finProdFinEquiv.symm (e j)).1 := Subsingleton.elim _ _
    have h2 : (finProdFinEquiv.symm (e j)).2 = (finProdFinEquiv.symm (e k)).1 := Subsingleton.elim _ _
    have h3 : (finProdFinEquiv.symm (e k)).2 = (finProdFinEquiv.symm (e i)).1 := Subsingleton.elim _ _
    rw [ite_eq_left ⟨hi, hj⟩, ite_eq_left ⟨h1, h2, h3⟩]
  | succ n ih =>
    rw [tpow_succ, pow_succ, pow_succ, pow_succ]
    exact (kron_congr ih (ResEquiv.refl _)).trans (matMulTensor_kron _ _ _ _ _ _)

/-- Naive matrix multiplication shows `⟨a, b, c⟩ₘ ≤ ⟨a * b * c⟩ₜ`. -/
theorem matMulTensor_le_unitTensor (a b c : ℕ) :
    (⟨a, b, c⟩ₘ : Tensor3 K) ≤ ⟨a * b * c⟩ₜ := by
  let e : Fin a × Fin b × Fin c ≃ Fin (a * b * c) :=
    ((Equiv.prodAssoc _ _ _).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl _))).trans
      finProdFinEquiv
  let A : Matrix (Fin (a * b)) (Fin (a * b * c)) K := fun p t =>
    let ⟨i, j, _⟩ := e.symm t
    if p = finProdFinEquiv (i, j) then 1 else 0
  let B : Matrix (Fin (b * c)) (Fin (a * b * c)) K := fun q t =>
    let ⟨_, j, k⟩ := e.symm t
    if q = finProdFinEquiv (j, k) then 1 else 0
  let C : Matrix (Fin (c * a)) (Fin (a * b * c)) K := fun r t =>
    let ⟨i, _, k⟩ := e.symm t
    if r = finProdFinEquiv (k, i) then 1 else 0
  refine ⟨A, B, C, ?_⟩
  refine ext_mk fun p q r => ?_
  dsimp only [act, unitTensor]
  have hcollapse : ∀ t : Fin (a * b * c),
      (∑ t₂, ∑ t₃, A p t * B q t₂ * C r t₃ * (if t = t₂ ∧ t₂ = t₃ then (1 : K) else 0)) =
      A p t * B q t * C r t := by
    intro t
    rw [Fintype.sum_eq_single t (fun t₂ h₂ => by simp [Ne.symm h₂])]
    rw [Fintype.sum_eq_single t (fun t₃ h₃ => by simp [Ne.symm h₃])]
    simp
  simp_rw [hcollapse]
  rw [← Fintype.sum_equiv e (fun x => A p (e x) * B q (e x) * C r (e x)) _ (fun _ => rfl)]
  simp only [A, B, C, Equiv.symm_apply_apply]
  rcases hp : finProdFinEquiv.symm p with ⟨i, j⟩
  rcases hq : finProdFinEquiv.symm q with ⟨j', k⟩
  rcases hr : finProdFinEquiv.symm r with ⟨k', i'⟩
  have hp' : p = finProdFinEquiv (i, j) := (Equiv.symm_apply_eq finProdFinEquiv).mp hp
  have hq' : q = finProdFinEquiv (j', k) := (Equiv.symm_apply_eq finProdFinEquiv).mp hq
  have hr' : r = finProdFinEquiv (k', i') := (Equiv.symm_apply_eq finProdFinEquiv).mp hr
  by_cases hcond : j = j' ∧ k = k' ∧ i' = i
  · rcases hcond with ⟨rfl, rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
    rw [Fintype.sum_eq_single (i', j, k)]
    · simp [hp', hq', hr']
    · rintro ⟨i₀, j₀, k₀⟩ hne
      by_cases h1 : p = finProdFinEquiv (i₀, j₀)
      · have hij : i' = i₀ ∧ j = j₀ := by
          have := finProdFinEquiv.injective (hp'.symm.trans h1)
          exact Prod.mk.inj this
        rcases hij with ⟨rfl, rfl⟩
        have hk : k ≠ k₀ := fun hk => hne (by subst hk; rfl)
        have h2 : q ≠ finProdFinEquiv (j, k₀) := fun h2 =>
          hk (Prod.mk.inj (finProdFinEquiv.injective (hq'.symm.trans h2))).2
        simp [h2]
      · simp [h1]
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero ?_
    rintro ⟨i₀, j₀, k₀⟩ -
    by_cases h1 : p = finProdFinEquiv (i₀, j₀)
    · by_cases h2 : q = finProdFinEquiv (j₀, k₀)
      · by_cases h3 : r = finProdFinEquiv (k₀, i₀)
        · exfalso
          have hij := Prod.mk.inj (finProdFinEquiv.injective (hp'.symm.trans h1))
          have hjk := Prod.mk.inj (finProdFinEquiv.injective (hq'.symm.trans h2))
          have hki := Prod.mk.inj (finProdFinEquiv.injective (hr'.symm.trans h3))
          exact hcond ⟨hij.2.trans hjk.1.symm, hjk.2.trans hki.1.symm, hki.2.trans hij.1.symm⟩
        · simp [h3]
      · simp [h2]
    · simp [h1]

end Defs

section FieldResults

variable {K : Type*} [Field K]

/-- Mode-1 flattening rank of `⟨a, b, c⟩ₘ` is `a * b` whenever `c > 0`. -/
theorem flattenRank₁_matMulTensor {a b c : ℕ} (hc : 0 < c) :
    flattenRank₁ (⟨a, b, c⟩ₘ : Tensor3 K) = a * b := by
  apply le_antisymm
  · exact flattenRank₁_le_dim₁ _
  · let k₀ : Fin c := ⟨0, hc⟩
    let colMap : Fin (a * b) → Fin (b * c) × Fin (c * a) := fun p =>
      let ⟨i, j⟩ := finProdFinEquiv.symm p
      (finProdFinEquiv (j, k₀), finProdFinEquiv (k₀, i))
    have hsub :
        (flatten₁ (⟨a, b, c⟩ₘ : Tensor3 K)).submatrix id colMap =
          (1 : Matrix (Fin (a * b)) (Fin (a * b)) K) := by
      ext p₁ p₂
      simp only [Matrix.submatrix_apply, id_eq, flatten₁, colMap, Matrix.one_apply,
        Equiv.symm_apply_apply]
      have hiff :
          ((finProdFinEquiv.symm p₁).2 = (finProdFinEquiv.symm p₂).2 ∧
            True ∧
            (finProdFinEquiv.symm p₂).1 = (finProdFinEquiv.symm p₁).1) ↔
          p₁ = p₂ := by
        constructor
        · rintro ⟨h2, -, h1⟩
          exact finProdFinEquiv.symm.injective (Prod.ext h1.symm h2)
        · rintro rfl
          exact ⟨rfl, trivial, rfl⟩
      by_cases h : p₁ = p₂
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
    calc
      a * b = (1 : Matrix (Fin (a * b)) (Fin (a * b)) K).rank := by
        rw [Matrix.rank_one, Fintype.card_fin]
      _ = ((flatten₁ (⟨a, b, c⟩ₘ : Tensor3 K)).submatrix id colMap).rank := by rw [hsub]
      _ ≤ flattenRank₁ (⟨a, b, c⟩ₘ : Tensor3 K) := Matrix.rank_submatrix_le _ _ _

/-- Mode-2 flattening rank of `⟨a, b, c⟩ₘ` is `b * c` whenever `a > 0`. -/
theorem flattenRank₂_matMulTensor {a b c : ℕ} (ha : 0 < a) :
    flattenRank₂ (⟨a, b, c⟩ₘ : Tensor3 K) = b * c := by
  rw [flattenRank₂_eq_flattenRank₁_cycle, matMulTensor_cycle]
  exact flattenRank₁_matMulTensor ha

/-- Mode-3 flattening rank of `⟨a, b, c⟩ₘ` is `c * a` whenever `b > 0`. -/
theorem flattenRank₃_matMulTensor {a b c : ℕ} (hb : 0 < b) :
    flattenRank₃ (⟨a, b, c⟩ₘ : Tensor3 K) = c * a := by
  rw [flattenRank₃_eq_flattenRank₁_cycle_cycle, matMulTensor_cycle, matMulTensor_cycle]
  exact flattenRank₁_matMulTensor hb

/-- All three flattening ranks of the square matrix multiplication tensor `⟨n, n, n⟩ₘ` equal `n ^ 2`. -/
theorem flattenRank₁_matMulTensor_sq (n : ℕ) :
    flattenRank₁ (⟨n, n, n⟩ₘ : Tensor3 K) = n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle := flattenRank₁_le_dim₁ (⟨0, 0, 0⟩ₘ : Tensor3 K)
    simpa using hle
  · rw [flattenRank₁_matMulTensor hn, sq]

theorem flattenRank₂_matMulTensor_sq (n : ℕ) :
    flattenRank₂ (⟨n, n, n⟩ₘ : Tensor3 K) = n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle := flattenRank₂_le_dim₂ (⟨0, 0, 0⟩ₘ : Tensor3 K)
    simpa using hle
  · rw [flattenRank₂_matMulTensor hn, sq]

theorem flattenRank₃_matMulTensor_sq (n : ℕ) :
    flattenRank₃ (⟨n, n, n⟩ₘ : Tensor3 K) = n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle := flattenRank₃_le_dim₃ (⟨0, 0, 0⟩ₘ : Tensor3 K)
    simpa using hle
  · rw [flattenRank₃_matMulTensor hn, sq]

theorem tensorRank_matMulTensor_le (a b c : ℕ) :
    tensorRank (⟨a, b, c⟩ₘ : Tensor3 K) ≤ a * b * c :=
  tensorRank_le_of_le (matMulTensor_le_unitTensor a b c)

theorem sq_le_asympRank_matMulTensor (n : ℕ) :
    (n : ℝ) ^ 2 ≤ asympRank (⟨n, n, n⟩ₘ : Tensor3 K) := by
  have h := flattenRank₁_le_asympRank (⟨n, n, n⟩ₘ : Tensor3 K)
  rw [flattenRank₁_matMulTensor_sq] at h
  exact_mod_cast h

theorem asympRank_matMulTensor_le_cube (n : ℕ) :
    asympRank (⟨n, n, n⟩ₘ : Tensor3 K) ≤ (n : ℝ) ^ 3 := by
  have h1 := asympRank_le_tensorRank (⟨n, n, n⟩ₘ : Tensor3 K)
  have h2 : (tensorRank (⟨n, n, n⟩ₘ : Tensor3 K) : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hnat : tensorRank (⟨n, n, n⟩ₘ : Tensor3 K) ≤ n ^ 3 := by
      simpa [pow_succ, pow_two] using tensorRank_matMulTensor_le (K := K) n n n
    exact_mod_cast hnat
  exact h1.trans h2

/-- The matrix multiplication exponent `ω(K) = log₂ R̃(⟨2, 2, 2⟩ₘ)`. -/
noncomputable def omega (K : Type*) [Field K] : ℝ :=
  Real.log (asympRank (⟨2, 2, 2⟩ₘ : Tensor3 K)) / Real.log 2

/-- Flattening rank lower bound on the matrix multiplication exponent: `2 ≤ ω(K)`. -/
theorem two_le_omega : (2 : ℝ) ≤ omega K := by
  unfold omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have h4 : (2 : ℝ) ^ 2 ≤ asympRank (⟨2, 2, 2⟩ₘ : Tensor3 K) := sq_le_asympRank_matMulTensor 2
  have hlog : Real.log ((2 : ℝ) ^ 2) ≤ Real.log (asympRank (⟨2, 2, 2⟩ₘ : Tensor3 K)) :=
    Real.log_le_log (by norm_num) h4
  rw [Real.log_pow] at hlog
  simpa using hlog

/-- Naive matrix multiplication upper bound on the matrix multiplication exponent: `ω(K) ≤ 3`. -/
theorem omega_le_three : omega K ≤ (3 : ℝ) := by
  unfold omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2]
  have h4 : (0 : ℝ) < asympRank (⟨2, 2, 2⟩ₘ : Tensor3 K) :=
    lt_of_lt_of_le (by norm_num) (sq_le_asympRank_matMulTensor (K := K) 2)
  have h8 : asympRank (⟨2, 2, 2⟩ₘ : Tensor3 K) ≤ (2 : ℝ) ^ 3 := asympRank_matMulTensor_le_cube 2
  have hlog : Real.log (asympRank (⟨2, 2, 2⟩ₘ : Tensor3 K)) ≤ Real.log ((2 : ℝ) ^ 3) :=
    Real.log_le_log h4 h8
  rw [Real.log_pow] at hlog
  simpa using hlog

end FieldResults

end Tensor3

namespace SpectralPoint

variable {K : Type*} [Field K]

/-- The mode-1 and mode-2 flattening spectral points are distinct (separated by `⟨2, 1, 1⟩ₘ`). -/
theorem flattenSpectralPoint₁_ne_two :
    (flattenSpectralPoint₁ : SpectralPoint K) ≠ flattenSpectralPoint₂ := by
  intro h
  have hev := congrArg (fun φ : SpectralPoint K => φ ⟨2, 1, 1⟩ₘ) h
  simp only [flattenSpectralPoint₁_apply, flattenSpectralPoint₂_apply,
    Tensor3.flattenRank₁_matMulTensor (by decide : 0 < 1),
    Tensor3.flattenRank₂_matMulTensor (by decide : 0 < 2)] at hev
  norm_num at hev

/-- The mode-2 and mode-3 flattening spectral points are distinct (separated by `⟨1, 2, 1⟩ₘ`). -/
theorem flattenSpectralPoint₂_ne_three :
    (flattenSpectralPoint₂ : SpectralPoint K) ≠ flattenSpectralPoint₃ := by
  intro h
  have hev := congrArg (fun φ : SpectralPoint K => φ ⟨1, 2, 1⟩ₘ) h
  simp only [flattenSpectralPoint₂_apply, flattenSpectralPoint₃_apply,
    Tensor3.flattenRank₂_matMulTensor (by decide : 0 < 1),
    Tensor3.flattenRank₃_matMulTensor (by decide : 0 < 2)] at hev
  norm_num at hev

/-- The mode-1 and mode-3 flattening spectral points are distinct (separated by `⟨1, 2, 1⟩ₘ`). -/
theorem flattenSpectralPoint₁_ne_three :
    (flattenSpectralPoint₁ : SpectralPoint K) ≠ flattenSpectralPoint₃ := by
  intro h
  have hev := congrArg (fun φ : SpectralPoint K => φ ⟨1, 2, 1⟩ₘ) h
  simp only [flattenSpectralPoint₁_apply, flattenSpectralPoint₃_apply,
    Tensor3.flattenRank₁_matMulTensor (by decide : 0 < 1),
    Tensor3.flattenRank₃_matMulTensor (by decide : 0 < 2)] at hev
  norm_num at hev

end SpectralPoint

end TensorSpectrum
