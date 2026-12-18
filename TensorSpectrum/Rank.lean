module

public import TensorSpectrum.Flattening
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tensor Rank, Subrank, Asymptotic Rank/Subrank, and Asymptotic Restriction

This file defines and develops:
- `tensorRank T` (`R(T)`): minimum `r : ℕ` such that `T ≤ ⟨r⟩ₜ`.
- `subrank T` (`Q(T)`): maximum `r : ℕ` such that `⟨r⟩ₜ ≤ T`.
- `asympRank T` (`R̃(T)`): `inf_{n ≥ 1} R(T^{⊠n})^{1/n}`, with Fekete limit convergence
  via Mathlib's `Submultiplicative.tendsto_lim`.
- `asympSubrank T` (`Q̃(T)`): `sup_{n ≥ 1} Q(T^{⊠n})^{1/n}`, with Fekete limit convergence.
- `AsympRestrict S T` (`S ≲ₜ T`, `T ≳ₜ S`): Strassen's asymptotic restriction
  `∃ e = o(n), ∀ n, S^{⊠n} ≤ ⟨2^{e(n)}⟩ₜ ⊠ₜ T^{⊠n}`.
- `AsympRestrictPow S T`: the extra-copy asymptotic restriction
  `∃ e = o(n), ∀ n, S^{⊠n} ≤ T^{⊠(n + e(n))}`.

We prove preorder properties, monotonicity, comparison between the two asymptotic restriction
notions (showing they coincide whenever `∃ k > 0, ⟨2⟩ₜ ≤ T^{⊠k}`), and full characterizations
of asymptotic rank and subrank via asymptotic restriction.
-/

@[expose] public section

open Filter Set
open scoped Topology TensorSpectrum

namespace TensorSpectrum

namespace Tensor3

variable {K : Type*} [Field K]

/-! ### Tensor Rank `R(T)` -/

/-- Tensor rank `R(T)`: the minimum `r : ℕ` such that `T ≤ ⟨r⟩ₜ`. -/
noncomputable def tensorRank (T : Tensor3 K) : ℕ :=
  open Classical in Nat.find (p := fun r => T ≤ ⟨r⟩ₜ) ⟨T.dim₁ * T.dim₂, le_unitTensor_mul_dims T⟩

theorem le_unitTensor_tensorRank (T : Tensor3 K) :
    T ≤ ⟨tensorRank T⟩ₜ := by
  classical
  exact Nat.find_spec (p := fun r => T ≤ ⟨r⟩ₜ) ⟨T.dim₁ * T.dim₂, le_unitTensor_mul_dims T⟩

theorem tensorRank_le_of_le {T : Tensor3 K} {r : ℕ} (h : T ≤ ⟨r⟩ₜ) :
    tensorRank T ≤ r := by
  classical
  exact Nat.find_min' (p := fun r => T ≤ ⟨r⟩ₜ) ⟨T.dim₁ * T.dim₂, le_unitTensor_mul_dims T⟩ h

theorem tensorRank_le_iff {T : Tensor3 K} {r : ℕ} :
    tensorRank T ≤ r ↔ T ≤ ⟨r⟩ₜ :=
  ⟨fun h => (le_unitTensor_tensorRank T).trans (unitTensor_le_of_le h), tensorRank_le_of_le⟩

theorem tensorRank_mono {S T : Tensor3 K} (h : S ≤ T) :
    tensorRank S ≤ tensorRank T :=
  tensorRank_le_of_le (h.trans (le_unitTensor_tensorRank T))

theorem tensorRank_congr {S T : Tensor3 K} (h : S ≅ₜ T) :
    tensorRank S = tensorRank T :=
  le_antisymm (tensorRank_mono h.1) (tensorRank_mono h.2)

theorem tensorRank_directSum_le (T S : Tensor3 K) :
    tensorRank (T ⊕ₜ S) ≤ tensorRank T + tensorRank S := by
  rw [tensorRank_le_iff, ← unitTensor_add]
  exact directSum_mono (le_unitTensor_tensorRank T) (le_unitTensor_tensorRank S)

theorem tensorRank_kron_le (T S : Tensor3 K) :
    tensorRank (T ⊠ₜ S) ≤ tensorRank T * tensorRank S := by
  rw [tensorRank_le_iff, ← unitTensor_mul]
  exact kron_mono (le_unitTensor_tensorRank T) (le_unitTensor_tensorRank S)

theorem tensorRank_tpow_le (T : Tensor3 K) (n : ℕ) :
    tensorRank (T.tpow n) ≤ (tensorRank T) ^ n := by
  rw [tensorRank_le_iff, ← unitTensor_tpow]
  exact tpow_mono (le_unitTensor_tensorRank T) n

@[simp]
theorem tensorRank_unitTensor (r : ℕ) :
    tensorRank (⟨r⟩ₜ : Tensor3 K) = r :=
  le_antisymm (tensorRank_le_of_le le_rfl)
    (unitTensor_le_unitTensor_iff.mp (le_unitTensor_tensorRank ⟨r⟩ₜ))

theorem tensorRank_eq_zero_iff (T : Tensor3 K) :
    tensorRank T = 0 ↔ ∀ i j k, T.entry i j k = 0 := by
  rw [← Nat.le_zero, tensorRank_le_iff, le_unitTensor_zero_iff]

theorem flattenRank₁_le_tensorRank (T : Tensor3 K) : flattenRank₁ T ≤ tensorRank T := by
  simpa using flattenRank₁_mono (le_unitTensor_tensorRank T)

theorem flattenRank₂_le_tensorRank (T : Tensor3 K) : flattenRank₂ T ≤ tensorRank T := by
  simpa using flattenRank₂_mono (le_unitTensor_tensorRank T)

theorem flattenRank₃_le_tensorRank (T : Tensor3 K) : flattenRank₃ T ≤ tensorRank T := by
  simpa using flattenRank₃_mono (le_unitTensor_tensorRank T)

/-! ### Tensor Subrank `Q(T)` -/

/-- Tensor subrank `Q(T)`: the maximum `r : ℕ` such that `⟨r⟩ₜ ≤ T`. -/
noncomputable def subrank (T : Tensor3 K) : ℕ :=
  open Classical in Nat.findGreatest (fun r => (⟨r⟩ₜ : Tensor3 K) ≤ T) T.dim₁

theorem unitTensor_subrank_le (T : Tensor3 K) :
    ⟨subrank T⟩ₜ ≤ T := by
  classical
  exact Nat.findGreatest_spec (P := fun r => (⟨r⟩ₜ : Tensor3 K) ≤ T)
    (Nat.zero_le T.dim₁) (unitTensor_zero_le T)

theorem le_subrank_of_le {T : Tensor3 K} {r : ℕ} (h : ⟨r⟩ₜ ≤ T) :
    r ≤ subrank T := by
  classical
  exact Nat.le_findGreatest (le_dim₁_of_unitTensor_le h) h

theorem le_subrank_iff {T : Tensor3 K} {r : ℕ} :
    r ≤ subrank T ↔ ⟨r⟩ₜ ≤ T :=
  ⟨fun h => (unitTensor_le_of_le h).trans (unitTensor_subrank_le T), le_subrank_of_le⟩

theorem subrank_mono {S T : Tensor3 K} (h : S ≤ T) :
    subrank S ≤ subrank T :=
  le_subrank_of_le ((unitTensor_subrank_le S).trans h)

theorem subrank_congr {S T : Tensor3 K} (h : S ≅ₜ T) :
    subrank S = subrank T :=
  le_antisymm (subrank_mono h.1) (subrank_mono h.2)

theorem subrank_directSum_ge (T S : Tensor3 K) :
    subrank T + subrank S ≤ subrank (T ⊕ₜ S) := by
  rw [le_subrank_iff, ← unitTensor_add]
  exact directSum_mono (unitTensor_subrank_le T) (unitTensor_subrank_le S)

theorem subrank_kron_ge (T S : Tensor3 K) :
    subrank T * subrank S ≤ subrank (T ⊠ₜ S) := by
  rw [le_subrank_iff, ← unitTensor_mul]
  exact kron_mono (unitTensor_subrank_le T) (unitTensor_subrank_le S)

theorem subrank_tpow_ge (T : Tensor3 K) (n : ℕ) :
    (subrank T) ^ n ≤ subrank (T.tpow n) := by
  rw [le_subrank_iff, ← unitTensor_tpow]
  exact tpow_mono (unitTensor_subrank_le T) n

@[simp]
theorem subrank_unitTensor (r : ℕ) :
    subrank (⟨r⟩ₜ : Tensor3 K) = r :=
  le_antisymm (unitTensor_le_unitTensor_iff.mp (unitTensor_subrank_le ⟨r⟩ₜ))
    (le_subrank_of_le le_rfl)

theorem subrank_le_flattenRank₁ (T : Tensor3 K) : subrank T ≤ flattenRank₁ T :=
  le_flattenRank₁_of_unitTensor_le (unitTensor_subrank_le T)

theorem subrank_le_flattenRank₂ (T : Tensor3 K) : subrank T ≤ flattenRank₂ T := by
  simpa using flattenRank₂_mono (unitTensor_subrank_le T)

theorem subrank_le_flattenRank₃ (T : Tensor3 K) : subrank T ≤ flattenRank₃ T := by
  simpa using flattenRank₃_mono (unitTensor_subrank_le T)

theorem subrank_le_tensorRank (T : Tensor3 K) : subrank T ≤ tensorRank T :=
  (subrank_le_flattenRank₁ T).trans (flattenRank₁_le_tensorRank T)

theorem one_le_subrank_of_ne_zero {T : Tensor3 K} (h : ∃ i j k, T.entry i j k ≠ 0) :
    1 ≤ subrank T :=
  le_subrank_of_le (unitTensor_one_le_of_ne_zero h)

theorem subrank_eq_zero_iff (T : Tensor3 K) :
    subrank T = 0 ↔ ∀ i j k, T.entry i j k = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h1 := one_le_subrank_of_ne_zero hne
    omega
  · intro h
    have hle : subrank T ≤ tensorRank T := subrank_le_tensorRank T
    rw [(tensorRank_eq_zero_iff T).mpr h] at hle
    exact Nat.le_zero.mp hle

/-! ### Asymptotic Rank `R̃(T)` -/

theorem submultiplicative_tensorRank_tpow (T : Tensor3 K) :
    Submultiplicative (fun n : ℕ => (tensorRank (T.tpow n) : ℝ)) := by
  intro m n
  have hle : tensorRank (T.tpow (m + n)) ≤ tensorRank (T.tpow m) * tensorRank (T.tpow n) := by
    calc
      tensorRank (T.tpow (m + n))
        = tensorRank (T.tpow m ⊠ₜ T.tpow n) := tensorRank_congr (tpow_add T m n)
      _ ≤ tensorRank (T.tpow m) * tensorRank (T.tpow n) := tensorRank_kron_le _ _
  dsimp only
  exact_mod_cast hle

/-- Asymptotic rank `R̃(T) = inf_{n ≥ 1} R(T^{⊠n})^{1/n} = lim_{n → ∞} R(T^{⊠n})^{1/n}`. -/
noncomputable def asympRank (T : Tensor3 K) : ℝ :=
  sInf ((fun n : ℕ => (tensorRank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹) '' Ici 1)

theorem asympRank_eq_submultiplicative_lim (T : Tensor3 K) :
    asympRank T = (submultiplicative_tensorRank_tpow T).lim := rfl

/-- Fekete convergence for asymptotic rank: `R(T^{⊠n})^{1/n} → R̃(T)`. -/
theorem tendsto_asympRank (T : Tensor3 K) :
    Tendsto (fun n : ℕ => (tensorRank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (asympRank T)) :=
  (submultiplicative_tensorRank_tpow T).tendsto_lim (fun _ => Nat.cast_nonneg _)

theorem asympRank_le_rpow (T : Tensor3 K) {n : ℕ} (hn : n ≠ 0) :
    asympRank T ≤ (tensorRank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹ :=
  (submultiplicative_tensorRank_tpow T).lim_le_rpow (fun _ => Nat.cast_nonneg _) hn

theorem asympRank_nonneg (T : Tensor3 K) : 0 ≤ asympRank T := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨n, -, rfl⟩
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem asympRank_le_tensorRank (T : Tensor3 K) : asympRank T ≤ (tensorRank T : ℝ) := by
  have h1 := asympRank_le_rpow T (n := 1) one_ne_zero
  rw [tensorRank_congr (tpow_one T)] at h1
  simpa using h1

theorem asympRank_mono {S T : Tensor3 K} (h : S ≤ T) :
    asympRank S ≤ asympRank T := by
  refine le_of_tendsto_of_tendsto (tendsto_asympRank S) (tendsto_asympRank T) ?_
  filter_upwards with n
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (tensorRank_mono (tpow_mono h n)))
    (by positivity)

theorem asympRank_congr {S T : Tensor3 K} (h : S ≅ₜ T) :
    asympRank S = asympRank T :=
  le_antisymm (asympRank_mono h.1) (asympRank_mono h.2)

@[simp]
theorem asympRank_unitTensor (r : ℕ) :
    asympRank (⟨r⟩ₜ : Tensor3 K) = (r : ℝ) := by
  have hlim := tendsto_asympRank (⟨r⟩ₜ : Tensor3 K)
  have hev : ∀ᶠ n : ℕ in atTop,
      (tensorRank ((⟨r⟩ₜ : Tensor3 K).tpow n) : ℝ) ^ (n : ℝ)⁻¹ = (r : ℝ) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [unitTensor_tpow, tensorRank_unitTensor, Nat.cast_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

theorem asympRank_kron_le (S T : Tensor3 K) :
    asympRank (S ⊠ₜ T) ≤ asympRank S * asympRank T := by
  refine le_of_tendsto_of_tendsto (tendsto_asympRank (S ⊠ₜ T))
    ((tendsto_asympRank S).mul (tendsto_asympRank T)) ?_
  filter_upwards with n
  have hle : (tensorRank ((S ⊠ₜ T).tpow n) : ℝ) ≤
      (tensorRank (S.tpow n) : ℝ) * (tensorRank (T.tpow n) : ℝ) := by
    have hnat : tensorRank ((S ⊠ₜ T).tpow n) ≤
        tensorRank (S.tpow n) * tensorRank (T.tpow n) := by
      rw [tensorRank_congr (tpow_kron S T n)]
      exact tensorRank_kron_le _ _
    exact_mod_cast hnat
  calc
    (tensorRank ((S ⊠ₜ T).tpow n) : ℝ) ^ (n : ℝ)⁻¹
      ≤ ((tensorRank (S.tpow n) : ℝ) * (tensorRank (T.tpow n) : ℝ)) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ = (tensorRank (S.tpow n) : ℝ) ^ (n : ℝ)⁻¹ * (tensorRank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem flattenRank₁_le_asympRank (T : Tensor3 K) :
    (flattenRank₁ T : ℝ) ≤ asympRank T := by
  refine ge_of_tendsto (tendsto_asympRank T) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hle : ((flattenRank₁ T : ℝ) ^ n) ≤ (tensorRank (T.tpow n) : ℝ) := by
    have hnat : (flattenRank₁ T) ^ n ≤ tensorRank (T.tpow n) := by
      rw [← flattenRank₁_tpow]
      exact flattenRank₁_le_tensorRank _
    exact_mod_cast hnat
  calc
    (flattenRank₁ T : ℝ)
      = ((flattenRank₁ T : ℝ) ^ n) ^ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
    _ ≤ (tensorRank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)

theorem flattenRank₂_le_asympRank (T : Tensor3 K) :
    (flattenRank₂ T : ℝ) ≤ asympRank T := by
  refine ge_of_tendsto (tendsto_asympRank T) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hle : ((flattenRank₂ T : ℝ) ^ n) ≤ (tensorRank (T.tpow n) : ℝ) := by
    have hnat : (flattenRank₂ T) ^ n ≤ tensorRank (T.tpow n) := by
      rw [← flattenRank₂_tpow]
      exact flattenRank₂_le_tensorRank _
    exact_mod_cast hnat
  calc
    (flattenRank₂ T : ℝ)
      = ((flattenRank₂ T : ℝ) ^ n) ^ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
    _ ≤ (tensorRank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)

theorem flattenRank₃_le_asympRank (T : Tensor3 K) :
    (flattenRank₃ T : ℝ) ≤ asympRank T := by
  refine ge_of_tendsto (tendsto_asympRank T) ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hle : ((flattenRank₃ T : ℝ) ^ n) ≤ (tensorRank (T.tpow n) : ℝ) := by
    have hnat : (flattenRank₃ T) ^ n ≤ tensorRank (T.tpow n) := by
      rw [← flattenRank₃_tpow]
      exact flattenRank₃_le_tensorRank _
    exact_mod_cast hnat
  calc
    (flattenRank₃ T : ℝ)
      = ((flattenRank₃ T : ℝ) ^ n) ^ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
    _ ≤ (tensorRank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)

/-! ### Asymptotic Subrank `Q̃(T)` -/

/-- Asymptotic subrank `Q̃(T) = sup_{n ≥ 1} Q(T^{⊠n})^{1/n} = lim_{n → ∞} Q(T^{⊠n})^{1/n}`. -/
noncomputable def asympSubrank (T : Tensor3 K) : ℝ :=
  sSup ((fun n : ℕ => (subrank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹) '' Ici 1)

theorem bddAbove_subrank_tpow_rpow (T : Tensor3 K) :
    BddAbove ((fun n : ℕ => (subrank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹) '' Ici 1) := by
  refine ⟨(tensorRank T : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hle : (subrank (T.tpow n) : ℝ) ≤ (tensorRank T : ℝ) ^ n := by
    have hnat : subrank (T.tpow n) ≤ (tensorRank T) ^ n :=
      (subrank_le_tensorRank _).trans (tensorRank_tpow_le T n)
    exact_mod_cast hnat
  calc
    (subrank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹
      ≤ ((tensorRank T : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ = (tensorRank T : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), Real.rpow_one]

theorem rpow_le_asympSubrank (T : Tensor3 K) {n : ℕ} (hn : n ≠ 0) :
    (subrank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹ ≤ asympSubrank T :=
  le_csSup (bddAbove_subrank_tpow_rpow T) ⟨n, Nat.one_le_iff_ne_zero.mpr hn, rfl⟩

theorem subrank_le_asympSubrank (T : Tensor3 K) :
    (subrank T : ℝ) ≤ asympSubrank T := by
  have h1 := rpow_le_asympSubrank T (n := 1) one_ne_zero
  rw [subrank_congr (tpow_one T)] at h1
  simpa using h1

theorem asympSubrank_nonneg (T : Tensor3 K) : 0 ≤ asympSubrank T :=
  (Nat.cast_nonneg (subrank T)).trans (subrank_le_asympSubrank T)

theorem asympSubrank_le_asympRank (T : Tensor3 K) :
    asympSubrank T ≤ asympRank T := by
  refine csSup_le (Nonempty.image _ ⟨1, Set.self_mem_Ici⟩) ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have h1 : ∀ k : ℕ, k ≠ 0 →
      (subrank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹ ≤
        (tensorRank (T.tpow (k * n)) : ℝ) ^ ((k * n : ℕ) : ℝ)⁻¹ := by
    intro k hk
    have hnat : (subrank (T.tpow n)) ^ k ≤ tensorRank (T.tpow (k * n)) := by
      calc
        (subrank (T.tpow n)) ^ k ≤ subrank ((T.tpow n).tpow k) := subrank_tpow_ge _ k
        _ = subrank (T.tpow (n * k)) := (subrank_congr (tpow_mul T n k)).symm
        _ = subrank (T.tpow (k * n)) := by rw [mul_comm]
        _ ≤ tensorRank (T.tpow (k * n)) := subrank_le_tensorRank _
    have hreal : ((subrank (T.tpow n) : ℝ) ^ k) ≤ (tensorRank (T.tpow (k * n)) : ℝ) := by
      exact_mod_cast hnat
    have hpow : (subrank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹ =
        ((subrank (T.tpow n) : ℝ) ^ k) ^ ((k * n : ℕ) : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_mul]
    rw [hpow]
    exact Real.rpow_le_rpow (by positivity) hreal (by positivity)
  have hsub : Tendsto (fun k : ℕ => (tensorRank (T.tpow (k * n)) : ℝ) ^ ((k * n : ℕ) : ℝ)⁻¹)
      atTop (𝓝 (asympRank T)) := by
    have hmul : Tendsto (fun k : ℕ => k * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b =>
        ⟨b, fun k hk => le_trans hk (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hn0))⟩
    exact (tendsto_asympRank T).comp hmul
  refine ge_of_tendsto hsub ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  exact h1 k hk

theorem asympRank_eq_zero_iff (T : Tensor3 K) :
    asympRank T = 0 ↔ ∀ i j k, T.entry i j k = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h1 : (1 : ℝ) ≤ (subrank T : ℝ) := by
      exact_mod_cast one_le_subrank_of_ne_zero hne
    have h2 : (1 : ℝ) ≤ asympRank T :=
      h1.trans ((subrank_le_asympSubrank T).trans (asympSubrank_le_asympRank T))
    linarith
  · intro h
    have hle : asympRank T ≤ 0 := by
      calc asympRank T ≤ (tensorRank T : ℝ) := asympRank_le_tensorRank T
        _ = 0 := by simp [(tensorRank_eq_zero_iff T).mpr h]
    exact le_antisymm hle (asympRank_nonneg T)

theorem asympSubrank_mono {S T : Tensor3 K} (h : S ≤ T) :
    asympSubrank S ≤ asympSubrank T := by
  refine csSup_le (Nonempty.image _ ⟨1, Set.self_mem_Ici⟩) ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (subrank_mono (tpow_mono h n))) (by positivity)).trans
    (rpow_le_asympSubrank T hn0)

theorem asympSubrank_congr {S T : Tensor3 K} (h : S ≅ₜ T) :
    asympSubrank S = asympSubrank T :=
  le_antisymm (asympSubrank_mono h.1) (asympSubrank_mono h.2)

@[simp]
theorem asympSubrank_unitTensor (r : ℕ) :
    asympSubrank (⟨r⟩ₜ : Tensor3 K) = (r : ℝ) := by
  apply le_antisymm
  · exact (asympSubrank_le_asympRank ⟨r⟩ₜ).trans_eq (asympRank_unitTensor r)
  · simpa using subrank_le_asympSubrank (⟨r⟩ₜ : Tensor3 K)

/-- Fekete convergence for asymptotic subrank: `Q(T^{⊠n})^{1/n} → Q̃(T)`. -/
theorem tendsto_asympSubrank (T : Tensor3 K) :
    Tendsto (fun n : ℕ => (subrank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (asympSubrank T)) := by
  by_cases hz : ∀ i j k, T.entry i j k = 0
  · have hQ0 : asympSubrank T = 0 := by
      apply le_antisymm
      · exact (asympSubrank_le_asympRank T).trans_eq ((asympRank_eq_zero_iff T).mpr hz)
      · exact asympSubrank_nonneg T
    rw [hQ0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have htn : ∀ i j k, (T.tpow n).entry i j k = 0 := by
      cases n with
      | zero => exact (hn rfl).elim
      | succ m =>
        intro i j k
        change (T.tpow m ⊠ₜ T).entry i j k = 0
        simp [hz]
    rw [(subrank_eq_zero_iff (T.tpow n)).mpr htn, Nat.cast_zero,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn))]
  · push Not at hz
    have hpos : ∀ n : ℕ, (0 : ℝ) < (subrank (T.tpow n) : ℝ) := fun n => by
      have h1 := one_le_subrank_of_ne_zero (exists_entry_ne_zero_tpow hz n)
      exact_mod_cast Nat.pos_of_ne_zero (by omega)
    let v : ℕ → ℝ := fun n => ((subrank (T.tpow n) : ℝ))⁻¹
    have hv_sub : Submultiplicative v := by
      intro m n
      simp only [v, ← mul_inv]
      refine inv_anti₀ (mul_pos (hpos m) (hpos n)) ?_
      have hnat : subrank (T.tpow m) * subrank (T.tpow n) ≤ subrank (T.tpow (m + n)) := by
        rw [subrank_congr (tpow_add T m n)]
        exact subrank_kron_ge _ _
      exact_mod_cast hnat
    have hv_nonneg : ∀ n, 0 ≤ v n := fun n => le_of_lt (inv_pos.mpr (hpos n))
    have hlim_v := hv_sub.tendsto_lim hv_nonneg
    have hQ_pos : 0 < asympSubrank T :=
      lt_of_lt_of_le
        (by exact_mod_cast Nat.pos_of_ne_zero (by have := one_le_subrank_of_ne_zero hz; omega))
        (subrank_le_asympSubrank T)
    have hinv_le : (asympSubrank T)⁻¹ ≤ hv_sub.lim := by
      refine le_csInf (Nonempty.image _ ⟨1, Set.self_mem_Ici⟩) ?_
      rintro _ ⟨n, hn, rfl⟩
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      simp only [v, Real.inv_rpow (le_of_lt (hpos n))]
      exact inv_anti₀ (Real.rpow_pos_of_pos (hpos n) _) (rpow_le_asympSubrank T hn0)
    have hlim_pos : 0 < hv_sub.lim := lt_of_lt_of_le (inv_pos.mpr hQ_pos) hinv_le
    have hle_inv : hv_sub.lim ≤ (asympSubrank T)⁻¹ := by
      have hsup : asympSubrank T ≤ (hv_sub.lim)⁻¹ := by
        refine csSup_le (Nonempty.image _ ⟨1, Set.self_mem_Ici⟩) ?_
        rintro _ ⟨n, hn, rfl⟩
        have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
        have hstep : hv_sub.lim ≤ ((subrank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹)⁻¹ := by
          have := hv_sub.lim_le_rpow hv_nonneg hn0
          simpa only [v, Real.inv_rpow (le_of_lt (hpos n))] using this
        have := inv_anti₀ hlim_pos hstep
        simpa only [inv_inv] using this
      have := inv_anti₀ hQ_pos hsup
      simpa only [inv_inv] using this
    have hlim_eq : hv_sub.lim = (asympSubrank T)⁻¹ := le_antisymm hle_inv hinv_le
    have hinv := hlim_v.inv₀ (by rw [hlim_eq]; exact inv_ne_zero hQ_pos.ne')
    rw [hlim_eq, inv_inv] at hinv
    refine hinv.congr' ?_
    filter_upwards with n
    simp only [v, Real.inv_rpow (le_of_lt (hpos n)), inv_inv]

theorem asympSubrank_kron_ge (S T : Tensor3 K) :
    asympSubrank S * asympSubrank T ≤ asympSubrank (S ⊠ₜ T) := by
  refine le_of_tendsto_of_tendsto ((tendsto_asympSubrank S).mul (tendsto_asympSubrank T))
    (tendsto_asympSubrank (S ⊠ₜ T)) ?_
  filter_upwards with n
  have hle : (subrank (S.tpow n) : ℝ) * (subrank (T.tpow n) : ℝ) ≤
      (subrank ((S ⊠ₜ T).tpow n) : ℝ) := by
    have hnat : subrank (S.tpow n) * subrank (T.tpow n) ≤
        subrank ((S ⊠ₜ T).tpow n) := by
      rw [subrank_congr (tpow_kron S T n)]
      exact subrank_kron_ge _ _
    exact_mod_cast hnat
  calc
    (subrank (S.tpow n) : ℝ) ^ (n : ℝ)⁻¹ * (subrank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹
      = ((subrank (S.tpow n) : ℝ) * (subrank (T.tpow n) : ℝ)) ^ (n : ℝ)⁻¹ :=
        (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm
    _ ≤ (subrank ((S ⊠ₜ T).tpow n) : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)

/-! ### Asymptotic Restriction (`≲ₜ` and `AsympRestrictPow`) -/

/-- Strassen's asymptotic restriction `S ≲ₜ T` (equivalently `T ≳ₜ S`):
there exists `e : ℕ → ℕ` with `e(n)/n → 0` such that `S^{⊠n} ≤ ⟨2^{e(n)}⟩ₜ ⊠ₜ T^{⊠n}` for all `n`. -/
def AsympRestrict (S T : Tensor3 K) : Prop :=
  ∃ e : ℕ → ℕ,
    Tendsto (fun n : ℕ => (e n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
    ∀ n : ℕ, S.tpow n ≤ ⟨2 ^ e n⟩ₜ ⊠ₜ T.tpow n

scoped[TensorSpectrum] infix:50 " ≲ₜ " => Tensor3.AsympRestrict
scoped[TensorSpectrum] infix:50 " ≳ₜ " => fun T S => Tensor3.AsympRestrict S T

/-- Extra-copy asymptotic restriction:
there exists `e : ℕ → ℕ` with `e(n)/n → 0` such that `S^{⊠n} ≤ T^{⊠(n + e(n))}` for all `n`. -/
def AsympRestrictPow (S T : Tensor3 K) : Prop :=
  ∃ e : ℕ → ℕ,
    Tendsto (fun n : ℕ => (e n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
    ∀ n : ℕ, S.tpow n ≤ T.tpow (n + e n)

theorem AsympRestrict.of_le {S T : Tensor3 K} (h : S ≤ T) : S ≲ₜ T := by
  refine ⟨fun _ => 0, by simp, fun n => ?_⟩
  simpa using (tpow_mono h n).trans (one_kron (T.tpow n)).2

@[refl]
theorem AsympRestrict.refl (T : Tensor3 K) : T ≲ₜ T :=
  AsympRestrict.of_le le_rfl

@[trans]
theorem AsympRestrict.trans {R S T : Tensor3 K} (h₁ : R ≲ₜ S) (h₂ : S ≲ₜ T) : R ≲ₜ T := by
  rcases h₁ with ⟨e₁, he₁, hRS⟩
  rcases h₂ with ⟨e₂, he₂, hST⟩
  refine ⟨fun n => e₁ n + e₂ n, ?_, fun n => ?_⟩
  · have hsum : Tendsto (fun n : ℕ => (e₁ n : ℝ) / (n : ℝ) + (e₂ n : ℝ) / (n : ℝ))
        atTop (𝓝 (0 + 0)) := he₁.add he₂
    rw [add_zero] at hsum
    refine hsum.congr fun n => ?_
    simp [Nat.cast_add, add_div]
  · calc
      R.tpow n ≤ ⟨2 ^ e₁ n⟩ₜ ⊠ₜ S.tpow n := hRS n
      _ ≤ ⟨2 ^ e₁ n⟩ₜ ⊠ₜ (⟨2 ^ e₂ n⟩ₜ ⊠ₜ T.tpow n) := kron_mono le_rfl (hST n)
      _ ≤ (⟨2 ^ e₁ n⟩ₜ ⊠ₜ ⟨2 ^ e₂ n⟩ₜ) ⊠ₜ T.tpow n := (kron_assoc _ _ _).2
      _ = ⟨2 ^ (e₁ n + e₂ n)⟩ₜ ⊠ₜ T.tpow n := by rw [unitTensor_mul, pow_add]

theorem AsympRestrict.kron_mono {S₁ T₁ S₂ T₂ : Tensor3 K}
    (h₁ : S₁ ≲ₜ T₁) (h₂ : S₂ ≲ₜ T₂) : S₁ ⊠ₜ S₂ ≲ₜ T₁ ⊠ₜ T₂ := by
  rcases h₁ with ⟨e₁, he₁, hST₁⟩
  rcases h₂ with ⟨e₂, he₂, hST₂⟩
  refine ⟨fun n => e₁ n + e₂ n, ?_, fun n => ?_⟩
  · have hsum := he₁.add he₂
    rw [add_zero] at hsum
    exact hsum.congr fun n => by simp [Nat.cast_add, add_div]
  · calc
      (S₁ ⊠ₜ S₂).tpow n ≤ S₁.tpow n ⊠ₜ S₂.tpow n := (tpow_kron S₁ S₂ n).1
      _ ≤ (⟨2 ^ e₁ n⟩ₜ ⊠ₜ T₁.tpow n) ⊠ₜ (⟨2 ^ e₂ n⟩ₜ ⊠ₜ T₂.tpow n) :=
        Tensor3.kron_mono (hST₁ n) (hST₂ n)
      _ ≤ (⟨2 ^ e₁ n⟩ₜ ⊠ₜ ⟨2 ^ e₂ n⟩ₜ) ⊠ₜ (T₁.tpow n ⊠ₜ T₂.tpow n) := by
        have heq :
            (⟨2 ^ e₁ n⟩ₜ ⊠ₜ T₁.tpow n) ⊠ₜ (⟨2 ^ e₂ n⟩ₜ ⊠ₜ T₂.tpow n) ≅ₜ
              (⟨2 ^ e₁ n⟩ₜ ⊠ₜ ⟨2 ^ e₂ n⟩ₜ) ⊠ₜ (T₁.tpow n ⊠ₜ T₂.tpow n) := by
          calc
            (⟨2 ^ e₁ n⟩ₜ ⊠ₜ T₁.tpow n) ⊠ₜ (⟨2 ^ e₂ n⟩ₜ ⊠ₜ T₂.tpow n)
              ≅ₜ ⟨2 ^ e₁ n⟩ₜ ⊠ₜ (T₁.tpow n ⊠ₜ (⟨2 ^ e₂ n⟩ₜ ⊠ₜ T₂.tpow n)) := kron_assoc _ _ _
            _ ≅ₜ ⟨2 ^ e₁ n⟩ₜ ⊠ₜ ((T₁.tpow n ⊠ₜ ⟨2 ^ e₂ n⟩ₜ) ⊠ₜ T₂.tpow n) :=
                kron_congr (ResEquiv.refl _) (kron_assoc _ _ _).symm
            _ ≅ₜ ⟨2 ^ e₁ n⟩ₜ ⊠ₜ ((⟨2 ^ e₂ n⟩ₜ ⊠ₜ T₁.tpow n) ⊠ₜ T₂.tpow n) :=
                kron_congr (ResEquiv.refl _) (kron_congr (kron_comm _ _) (ResEquiv.refl _))
            _ ≅ₜ ⟨2 ^ e₁ n⟩ₜ ⊠ₜ (⟨2 ^ e₂ n⟩ₜ ⊠ₜ (T₁.tpow n ⊠ₜ T₂.tpow n)) :=
                kron_congr (ResEquiv.refl _) (kron_assoc _ _ _)
            _ ≅ₜ (⟨2 ^ e₁ n⟩ₜ ⊠ₜ ⟨2 ^ e₂ n⟩ₜ) ⊠ₜ (T₁.tpow n ⊠ₜ T₂.tpow n) :=
                (kron_assoc _ _ _).symm
        exact heq.1
      _ ≤ ⟨2 ^ (e₁ n + e₂ n)⟩ₜ ⊠ₜ (T₁ ⊠ₜ T₂).tpow n := by
        rw [unitTensor_mul, pow_add]
        exact Tensor3.kron_mono le_rfl (tpow_kron T₁ T₂ n).2

theorem AsympRestrict.asympRank_mono {S T : Tensor3 K} (h : S ≲ₜ T) :
    asympRank S ≤ asympRank T := by
  rcases h with ⟨e, he, hST⟩
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((e n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have := (Real.continuousAt_const_rpow (a := (2 : ℝ)) (by norm_num)).tendsto.comp he
    simpa only [Function.comp_def, Real.rpow_zero] using this
  have hprod : Tendsto
      (fun n : ℕ => (2 : ℝ) ^ ((e n : ℝ) / (n : ℝ)) * (tensorRank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (1 * asympRank T)) :=
    h2.mul (tendsto_asympRank T)
  rw [one_mul] at hprod
  refine le_of_tendsto_of_tendsto (tendsto_asympRank S) hprod ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hnat : tensorRank (S.tpow n) ≤ 2 ^ e n * tensorRank (T.tpow n) := by
    calc
      tensorRank (S.tpow n)
        ≤ tensorRank (⟨2 ^ e n⟩ₜ ⊠ₜ T.tpow n) := tensorRank_mono (hST n)
      _ ≤ tensorRank (⟨2 ^ e n⟩ₜ : Tensor3 K) * tensorRank (T.tpow n) := tensorRank_kron_le _ _
      _ = 2 ^ e n * tensorRank (T.tpow n) := by rw [tensorRank_unitTensor]
  have hreal : (tensorRank (S.tpow n) : ℝ) ≤ (2 : ℝ) ^ e n * (tensorRank (T.tpow n) : ℝ) := by
    exact_mod_cast hnat
  calc
    (tensorRank (S.tpow n) : ℝ) ^ (n : ℝ)⁻¹
      ≤ ((2 : ℝ) ^ e n * (tensorRank (T.tpow n) : ℝ)) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hreal (by positivity)
    _ = ((2 : ℝ) ^ e n) ^ (n : ℝ)⁻¹ * (tensorRank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ ((e n : ℝ) / (n : ℝ)) * (tensorRank (T.tpow n) : ℝ) ^ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]

/-! ### Properties of `AsympRestrictPow` and Comparison -/

theorem AsympRestrictPow.of_le {S T : Tensor3 K} (h : S ≤ T) : AsympRestrictPow S T :=
  ⟨fun _ => 0, by simp, fun n => by simpa using tpow_mono h n⟩

@[refl]
theorem AsympRestrictPow.refl (T : Tensor3 K) : AsympRestrictPow T T :=
  AsympRestrictPow.of_le le_rfl

@[trans]
theorem AsympRestrictPow.trans {R S T : Tensor3 K}
    (h₁ : AsympRestrictPow R S) (h₂ : AsympRestrictPow S T) : AsympRestrictPow R T := by
  rcases h₁ with ⟨e₁, he₁, hRS⟩
  rcases h₂ with ⟨e₂, he₂, hST⟩
  refine ⟨fun n => e₁ n + e₂ (n + e₁ n), ?_, fun n => ?_⟩
  · have hgrow : Tendsto (fun n : ℕ => n + e₁ n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n (e₁ n)) tendsto_id
    have he₂' : Tendsto (fun n : ℕ => (e₂ (n + e₁ n) : ℝ) / ((n + e₁ n : ℕ) : ℝ)) atTop (𝓝 0) :=
      he₂.comp hgrow
    have hfac : Tendsto (fun n : ℕ => (1 : ℝ) + (e₁ n : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add he₁
    have hlim : Tendsto
        (fun n : ℕ => (e₁ n : ℝ) / (n : ℝ) +
          ((e₂ (n + e₁ n) : ℝ) / ((n + e₁ n : ℕ) : ℝ)) * (1 + (e₁ n : ℝ) / (n : ℝ)))
        atTop (𝓝 (0 + 0 * (1 + 0))) :=
      he₁.add (he₂'.mul hfac)
    simp only [add_zero, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hne : ((n + e₁ n : ℕ) : ℝ) ≠ 0 := by
      have : n + e₁ n ≠ 0 := by omega
      exact Nat.cast_ne_zero.mpr this
    push_cast
    field_simp
  · rw [← Nat.add_assoc]
    exact (hRS n).trans (hST (n + e₁ n))

/-- Extra-copy asymptotic restriction always implies Strassen's `2^{o(n)}` asymptotic restriction. -/
theorem AsympRestrictPow.toAsympRestrict {S T : Tensor3 K} (h : AsympRestrictPow S T) :
    S ≲ₜ T := by
  rcases h with ⟨e, he, hST⟩
  by_cases hz : ∀ i j k, T.entry i j k = 0
  · have hS0 : S ≤ ⟨0⟩ₜ := by
      have h1 := hST 1
      have hTpow0 : ∀ i j k, (T.tpow (1 + e 1)).entry i j k = 0 := by
        intro i j k
        have : 1 + e 1 = (e 1) + 1 := by omega
        have htr : T.tpow (1 + e 1) = T.tpow (e 1) ⊠ₜ T := by
          rw [this, tpow_succ]
        rw [entry_eq_of_eq htr]
        simp [kron, hz]
      exact (tpow_one S).2.trans (h1.trans ((le_unitTensor_zero_iff _).mpr hTpow0))
    exact AsympRestrict.of_le (hS0.trans (unitTensor_zero_le T))
  · let c : ℕ := Nat.log 2 (tensorRank T) + 1
    have hc : tensorRank T ≤ 2 ^ c := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _).le
    refine ⟨fun n => c * e n, ?_, fun n => ?_⟩
    · have hlim : Tendsto (fun n : ℕ => (c : ℝ) * ((e n : ℝ) / (n : ℝ))) atTop (𝓝 ((c : ℝ) * 0)) :=
        tendsto_const_nhds.mul he
      rw [mul_zero] at hlim
      refine hlim.congr fun n => ?_
      rw [Nat.cast_mul, mul_div_assoc]
    · calc
        S.tpow n ≤ T.tpow (n + e n) := hST n
        _ ≤ T.tpow n ⊠ₜ T.tpow (e n) := (tpow_add T n (e n)).1
        _ ≤ T.tpow n ⊠ₜ ⟨2 ^ (c * e n)⟩ₜ := by
          refine Tensor3.kron_mono le_rfl ?_
          rw [pow_mul, ← unitTensor_tpow]
          exact tpow_mono ((le_unitTensor_tensorRank T).trans (unitTensor_le_of_le hc)) (e n)
        _ ≤ ⟨2 ^ (c * e n)⟩ₜ ⊠ₜ T.tpow n := (kron_comm _ _).1

/-- Whenever `⟨2⟩ₜ ≤ T^{⊠k}` for some `k ≥ 1` (in particular whenever `1 < asympSubrank T`),
Strassen's asymptotic restriction `S ≲ₜ T` is equivalent to `AsympRestrictPow S T`. -/
theorem AsympRestrict.toAsympRestrictPow_of_unitTensor_two_le {S T : Tensor3 K}
    {k : ℕ} (h2 : ⟨2⟩ₜ ≤ T.tpow k) (h : S ≲ₜ T) :
    AsympRestrictPow S T := by
  rcases h with ⟨e, he, hST⟩
  refine ⟨fun n => k * e n, ?_, fun n => ?_⟩
  · have hlim : Tendsto (fun n : ℕ => (k : ℝ) * ((e n : ℝ) / (n : ℝ))) atTop (𝓝 ((k : ℝ) * 0)) :=
      tendsto_const_nhds.mul he
    rw [mul_zero] at hlim
    refine hlim.congr fun n => ?_
    rw [Nat.cast_mul, mul_div_assoc]
  · calc
      S.tpow n ≤ ⟨2 ^ e n⟩ₜ ⊠ₜ T.tpow n := hST n
      _ ≤ (T.tpow k).tpow (e n) ⊠ₜ T.tpow n := by
        rw [← unitTensor_tpow]
        exact Tensor3.kron_mono (tpow_mono h2 (e n)) le_rfl
      _ ≤ T.tpow (k * e n) ⊠ₜ T.tpow n := Tensor3.kron_mono (tpow_mul T k (e n)).2 le_rfl
      _ ≤ T.tpow n ⊠ₜ T.tpow (k * e n) := (kron_comm _ _).1
      _ ≤ T.tpow (n + k * e n) := (tpow_add T n (k * e n)).2

theorem AsympRestrictPow.asympRank_mono {S T : Tensor3 K} (h : AsympRestrictPow S T) :
    asympRank S ≤ asympRank T :=
  h.toAsympRestrict.asympRank_mono

theorem AsympRestrictPow.asympSubrank_mono {S T : Tensor3 K} (h : AsympRestrictPow S T) :
    asympSubrank S ≤ asympSubrank T := by
  rcases h with ⟨e, he, hST⟩
  by_cases hS0 : asympSubrank S = 0
  · rw [hS0]; exact asympSubrank_nonneg T
  · have hSpos : 0 < asympSubrank S := lt_of_le_of_ne (asympSubrank_nonneg S) (Ne.symm hS0)
    have hgrow : Tendsto (fun n : ℕ => n + e n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n (e n)) tendsto_id
    have hTlim : Tendsto
        (fun n : ℕ => (subrank (T.tpow (n + e n)) : ℝ) ^ ((n + e n : ℕ) : ℝ)⁻¹)
        atTop (𝓝 (asympSubrank T)) :=
      (tendsto_asympSubrank T).comp hgrow
    have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n + e n : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hden : Tendsto (fun n : ℕ => (1 : ℝ) + (e n : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add he
      rw [add_zero] at hden
      have hinv := hden.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      push_cast
      field_simp
    have hSlim : Tendsto
        (fun n : ℕ => ((subrank (S.tpow n) : ℝ) ^ (n : ℝ)⁻¹) ^ ((n : ℝ) / ((n + e n : ℕ) : ℝ)))
        atTop (𝓝 ((asympSubrank S) ^ (1 : ℝ))) :=
      (tendsto_asympSubrank S).rpow hratio (Or.inl hSpos.ne')
    rw [Real.rpow_one] at hSlim
    refine le_of_tendsto_of_tendsto hSlim hTlim ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hexp : (n : ℝ)⁻¹ * ((n : ℝ) / ((n + e n : ℕ) : ℝ)) = ((n + e n : ℕ) : ℝ)⁻¹ := by
      field_simp
    rw [← Real.rpow_mul (Nat.cast_nonneg _), hexp]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (subrank_mono (hST n))) (by positivity)

/-! ### Characterizations of Asymptotic Rank and Subrank via Asymptotic Restriction -/

/-- For every `r : ℕ`, `S ≲ₜ ⟨r⟩ₜ` holds iff `asympRank S ≤ r`. -/
theorem asympRestrict_unitTensor_iff {S : Tensor3 K} {r : ℕ} :
    S ≲ₜ ⟨r⟩ₜ ↔ asympRank S ≤ (r : ℝ) := by
  constructor
  · intro h
    simpa using h.asympRank_mono
  · intro hle
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : asympRank S = 0 := le_antisymm (by simpa using hle) (asympRank_nonneg S)
      have hz := (asympRank_eq_zero_iff S).mp h0
      exact AsympRestrict.of_le ((le_unitTensor_zero_iff S).mpr hz)
    · have hex : ∀ n : ℕ, ∃ k : ℕ, tensorRank (S.tpow n) ≤ 2 ^ k * r ^ n := fun n => by
        refine ⟨tensorRank (S.tpow n), ?_⟩
        have h1 : 1 ≤ r ^ n := Nat.one_le_pow n r hr
        exact (Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by omega)))
      classical
      let e : ℕ → ℕ := fun n => Nat.find (hex n)
      refine ⟨e, ?_, fun n => ?_⟩
      · rw [Metric.tendsto_atTop]
        intro ε hε
        have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
        have hc : asympRank S < (r : ℝ) * (2 : ℝ) ^ (ε / 2) := by
          have h2gt : (1 : ℝ) < (2 : ℝ) ^ (ε / 2) :=
            Real.one_lt_rpow (by norm_num) (by linarith)
          exact lt_of_le_of_lt hle (lt_mul_of_one_lt_right hrR h2gt)
        have hev := (tendsto_asympRank S).eventually (gt_mem_nhds hc)
        rw [Filter.eventually_atTop] at hev
        rcases hev with ⟨N₀, hN₀⟩
        refine ⟨max (max N₀ 1) (Nat.ceil (2 / ε) + 1), fun n hn => ?_⟩
        have hnN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans ((le_max_left _ _).trans hn)
        have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans ((le_max_left _ _).trans hn)
        have hnε : Nat.ceil (2 / ε) + 1 ≤ n := (le_max_right _ _).trans hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        let k : ℕ := Nat.ceil ((ε / 2) * (n : ℝ))
        have hk_le : e n ≤ k := by
          refine Nat.find_min' (hex n) ?_
          have hlt := hN₀ n hnN₀
          have hpow : (tensorRank (S.tpow n) : ℝ) < ((r : ℝ) * (2 : ℝ) ^ (ε / 2)) ^ n := by
            have := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt hn_pos
            rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
              Real.rpow_natCast] at this
            exact this
          have hmul_pow : ((r : ℝ) * (2 : ℝ) ^ (ε / 2)) ^ n ≤ (2 : ℝ) ^ k * (r : ℝ) ^ n := by
            rw [mul_pow, mul_comm ((r : ℝ) ^ n)]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((2 : ℝ) ^ (ε / 2)) n,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
          exact_mod_cast (hpow.trans_le hmul_pow).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        have hk_lt : (k : ℝ) < (ε / 2) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1_lt : (1 : ℝ) < (ε / 2) * (n : ℝ) := by
          have hceil : (2 / ε : ℝ) ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
          have hn_gt : (2 / ε : ℝ) < (n : ℝ) := by
            have : (Nat.ceil (2 / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnε
            linarith
          have := mul_lt_mul_of_pos_left hn_gt (by positivity : (0 : ℝ) < ε / 2)
          have heq : ε / 2 * (2 / ε) = 1 := by field_simp
          linarith
        have hen_lt : (e n : ℝ) < ε * (n : ℝ) := by
          have : (e n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_le
          linarith
        exact (div_lt_iff₀ hn_pos).mpr hen_lt
      · rw [unitTensor_tpow, unitTensor_mul, ← tensorRank_le_iff]
        exact Nat.find_spec (hex n)

/-- For every `r : ℕ`, `AsympRestrictPow S ⟨r⟩ₜ ↔ asympRank S ≤ r`. -/
theorem asympRestrictPow_unitTensor_iff {S : Tensor3 K} {r : ℕ} :
    AsympRestrictPow S ⟨r⟩ₜ ↔ asympRank S ≤ (r : ℝ) := by
  constructor
  · intro h; simpa using h.asympRank_mono
  · intro hle
    rcases r with _ | _ | r'
    · have h0 : asympRank S = 0 := le_antisymm (by simpa using hle) (asympRank_nonneg S)
      exact AsympRestrictPow.of_le ((le_unitTensor_zero_iff S).mpr ((asympRank_eq_zero_iff S).mp h0))
    · have h1 : flattenRank₁ S ≤ 1 := by
        have := (flattenRank₁_le_asympRank S).trans hle
        exact_mod_cast this
      have h2 : flattenRank₂ S ≤ 1 := by
        have := (flattenRank₂_le_asympRank S).trans hle
        exact_mod_cast this
      exact AsympRestrictPow.of_le (le_unitTensor_one_of_flattenRanks_le_one h1 h2)
    · have h2 : (⟨2⟩ₜ : Tensor3 K) ≤ (⟨r' + 2⟩ₜ : Tensor3 K).tpow 1 := by
        rw [unitTensor_tpow, pow_one]
        exact unitTensor_le_of_le (by omega)
      exact (asympRestrict_unitTensor_iff.mpr hle).toAsympRestrictPow_of_unitTensor_two_le h2

/-- For every `r : ℕ`, `AsympRestrictPow ⟨r⟩ₜ T ↔ r ≤ asympSubrank T`. -/
theorem unitTensor_asympRestrictPow_iff {T : Tensor3 K} {r : ℕ} :
    AsympRestrictPow ⟨r⟩ₜ T ↔ (r : ℝ) ≤ asympSubrank T := by
  constructor
  · intro h; simpa using h.asympSubrank_mono
  · intro hle
    rcases r with _ | _ | r'
    · refine ⟨fun _ => 0, by simp, fun n => ?_⟩
      cases n with
      | zero => exact le_rfl
      | succ m =>
        rw [Nat.add_zero, unitTensor_tpow, zero_pow (Nat.succ_ne_zero m)]
        exact unitTensor_zero_le _
    · have hne : ∃ i j k, T.entry i j k ≠ 0 := by
        by_contra hz
        push Not at hz
        have h0 : asympSubrank T = 0 := by
          apply le_antisymm
          · exact (asympSubrank_le_asympRank T).trans_eq ((asympRank_eq_zero_iff T).mpr hz)
          · exact asympSubrank_nonneg T
        simp at hle
        linarith
      exact AsympRestrictPow.of_le (unitTensor_one_le_of_ne_zero hne)
    · let r := r' + 2
      have hr_le : (r : ℝ) ≤ asympSubrank T := by
        have : r' + 1 + 1 = r := rfl
        rw [← this]; exact hle
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      have hQ2 : (2 : ℝ) ≤ asympSubrank T := hr2.trans hr_le
      have hex : ∀ n : ℕ, ∃ k : ℕ, r ^ n ≤ subrank (T.tpow (n + k)) := fun n => by
        have hlt : (3 / 2 : ℝ) < asympSubrank T := by linarith
        have hev := (tendsto_asympSubrank T).eventually (lt_mem_nhds hlt)
        rw [Filter.eventually_atTop] at hev
        rcases hev with ⟨N₀, hN₀⟩
        have hgrow : Tendsto (fun m : ℕ => (3 / 2 : ℝ) ^ m) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        rw [Filter.tendsto_atTop] at hgrow
        rcases (hgrow ((r : ℝ) ^ n)).exists_forall_of_atTop with ⟨N₁, hN₁⟩
        refine ⟨max N₀ N₁, ?_⟩
        have hm0 : N₀ ≤ n + max N₀ N₁ := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
        have hm1 : N₁ ≤ n + max N₀ N₁ := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
        have hmpos : (0 : ℝ) < ((n + max N₀ N₁ : ℕ) : ℝ) := by
          by_cases h0 : n + max N₀ N₁ = 0
          · have hsub := hN₀ 0 (by omega)
            simp at hsub
            linarith
          · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hstep := hN₀ (n + max N₀ N₁) hm0
        have hpow : (3 / 2 : ℝ) ^ (n + max N₀ N₁) < (subrank (T.tpow (n + max N₀ N₁)) : ℝ) := by
          have := Real.rpow_lt_rpow (by norm_num) hstep hmpos
          rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hmpos.ne', Real.rpow_one,
            Real.rpow_natCast] at this
          exact this
        have := (hN₁ (n + max N₀ N₁) hm1).trans_lt hpow
        exact_mod_cast this.le
      classical
      let e : ℕ → ℕ := fun n => Nat.find (hex n)
      refine ⟨e, ?_, fun n => ?_⟩
      · rw [Metric.tendsto_atTop]
        intro ε hε
        have hr1 : (1 : ℝ) < (r : ℝ) := by linarith
        have hexp_lt : (1 : ℝ) / (1 + ε / 2) < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
        let c : ℝ := (r : ℝ) ^ ((1 : ℝ) / (1 + ε / 2))
        have hc_lt : c < asympSubrank T :=
          (by simpa only [Real.rpow_one] using
            Real.rpow_lt_rpow_of_exponent_lt hr1 hexp_lt : c < (r : ℝ)).trans_le hr_le
        have hev := (tendsto_asympSubrank T).eventually (lt_mem_nhds hc_lt)
        rw [Filter.eventually_atTop] at hev
        rcases hev with ⟨N₀, hN₀⟩
        refine ⟨max (max N₀ 1) (Nat.ceil (2 / ε) + 1), fun n hn => ?_⟩
        have hnN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans ((le_max_left _ _).trans hn)
        have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans ((le_max_left _ _).trans hn)
        have hnε : Nat.ceil (2 / ε) + 1 ≤ n := (le_max_right _ _).trans hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        let k : ℕ := Nat.ceil ((ε / 2) * (n : ℝ))
        have hk_le : e n ≤ k := by
          refine Nat.find_min' (hex n) ?_
          have hmN₀ : N₀ ≤ n + k := hnN₀.trans (Nat.le_add_right n k)
          have hm_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlt := hN₀ (n + k) hmN₀
          have hpow : c ^ (n + k) < (subrank (T.tpow (n + k)) : ℝ) := by
            have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hlt hm_pos
            rw [Real.rpow_natCast c (n + k)] at h1
            rw [← Real.rpow_mul (Nat.cast_nonneg (subrank (T.tpow (n + k)))),
              inv_mul_cancel₀ hm_pos.ne', Real.rpow_one] at h1
            exact h1
          have hr_le_c : (r : ℝ) ^ n ≤ c ^ (n + k) := by
            rw [← Real.rpow_natCast (r : ℝ) n, ← Real.rpow_natCast c (n + k),
              show c = (r : ℝ) ^ ((1 : ℝ) / (1 + ε / 2)) from rfl,
              ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (r : ℝ))]
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            have hk_ge : (ε / 2) * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
            have hm_ge : (1 + ε / 2) * (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by
              push_cast; linarith
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε / 2)]
            linarith
          exact_mod_cast (hr_le_c.trans_lt hpow).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        have hk_lt : (k : ℝ) < (ε / 2) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1_lt : (1 : ℝ) < (ε / 2) * (n : ℝ) := by
          have hceil : (2 / ε : ℝ) ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
          have hn_gt : (2 / ε : ℝ) < (n : ℝ) := by
            have : (Nat.ceil (2 / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnε
            linarith
          have := mul_lt_mul_of_pos_left hn_gt (by positivity : (0 : ℝ) < ε / 2)
          have heq : ε / 2 * (2 / ε) = 1 := by field_simp
          linarith
        have hen_lt : (e n : ℝ) < ε * (n : ℝ) := by
          have : (e n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_le
          linarith
        exact (div_lt_iff₀ hn_pos).mpr hen_lt
      · rw [unitTensor_tpow, ← le_subrank_iff]
        exact Nat.find_spec (hex n)

end Tensor3

end TensorSpectrum
