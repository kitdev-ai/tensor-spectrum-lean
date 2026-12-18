module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Defs

/-!
# Foundations of Strassen's Asymptotic Spectrum of Tensors

This file defines 3-tensors over a commutative semiring (primarily a field `K`, e.g. `ℂ`),
the linear-map action and Strassen's restriction preorder `S ≤ T`, restriction equivalence
`S ≅ₜ T`, direct sum `T ⊕ₜ S`, Kronecker (tensor) product `T ⊠ₜ S`, unit tensors `⟨r⟩ₜ`,
tensor powers `tpow T n`, cyclic mode permutation `cycle`, semiring laws up to restriction
equivalence, and the quotient preordered commutative semiring `TensorQuot K`.

## Design Notes

We represent a 3-tensor over `K` as a bundled coordinate structure `Tensor3 K` carrying
dimensions `dim₁, dim₂, dim₃ : ℕ` and an entry array `Fin dim₁ → Fin dim₂ → Fin dim₃ → K`.
This keeps `Tensor3 K` in the same universe as `K` (avoiding universe bumps when forming
the topological space of spectral points `Tensor3 K → ℝ`), makes restriction across arbitrary
dimensions dependently clean, and aligns directly with Mathlib's `Matrix.rank`,
`Matrix.fromBlocks`, and `Matrix.kronecker`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

namespace TensorSpectrum

/-- A 3-tensor over `K` with bundled finite dimensions `dim₁, dim₂, dim₃`. -/
structure Tensor3 (K : Type*) where
  dim₁ : ℕ
  dim₂ : ℕ
  dim₃ : ℕ
  entry : Fin dim₁ → Fin dim₂ → Fin dim₃ → K

namespace Tensor3

section Basic

variable {K : Type*}

/-- Extensionality for two tensors with equal dimensions (propositional equality). -/
theorem ext_same_dims {S T : Tensor3 K}
    (h₁ : S.dim₁ = T.dim₁) (h₂ : S.dim₂ = T.dim₂) (h₃ : S.dim₃ = T.dim₃)
    (he : ∀ i j k, S.entry i j k = T.entry (i.cast h₁) (j.cast h₂) (k.cast h₃)) :
    S = T := by
  cases S; cases T
  simp only at h₁ h₂ h₃ he
  subst h₁; subst h₂; subst h₃
  congr
  funext i j k
  exact he i j k

/-- Extensionality for two tensors with definitionally identical dimensions (no `Fin.cast`). -/
theorem ext_mk {a b c : ℕ} {e₁ e₂ : Fin a → Fin b → Fin c → K}
    (h : ∀ i j k, e₁ i j k = e₂ i j k) :
    (Tensor3.mk a b c e₁ : Tensor3 K) = Tensor3.mk a b c e₂ := by
  congr 1
  funext i j k
  exact h i j k

/-- Entry equality extracted from tensor equality (works cleanly even with dependent indices). -/
theorem entry_eq_of_eq {S T : Tensor3 K} (h : S = T)
    (i : Fin S.dim₁) (j : Fin S.dim₂) (k : Fin S.dim₃) :
    S.entry i j k =
      T.entry (i.cast (congrArg dim₁ h)) (j.cast (congrArg dim₂ h)) (k.cast (congrArg dim₃ h)) := by
  subst h; rfl

/-- Entry equality when dimensions are definitionally equal. -/
theorem entry_eq_of_eq_mk {a b c : ℕ} {e₁ e₂ : Fin a → Fin b → Fin c → K}
    (h : (Tensor3.mk a b c e₁ : Tensor3 K) = Tensor3.mk a b c e₂)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    e₁ i j k = e₂ i j k := by
  have he := entry_eq_of_eq h i j k
  simpa only [Fin.cast_refl, id_eq] using he

/-- Cyclic permutation of the three modes: `(a, b, c) ↦ (b, c, a)`. -/
@[reducible]
def cycle (T : Tensor3 K) : Tensor3 K where
  dim₁ := T.dim₂
  dim₂ := T.dim₃
  dim₃ := T.dim₁
  entry j k i := T.entry i j k

@[simp] theorem cycle_dim₁ (T : Tensor3 K) : T.cycle.dim₁ = T.dim₂ := rfl
@[simp] theorem cycle_dim₂ (T : Tensor3 K) : T.cycle.dim₂ = T.dim₃ := rfl
@[simp] theorem cycle_dim₃ (T : Tensor3 K) : T.cycle.dim₃ = T.dim₁ := rfl
@[simp] theorem cycle_entry (T : Tensor3 K) (j k i) : T.cycle.entry j k i = T.entry i j k := rfl

@[simp]
theorem cycle_cycle_cycle (T : Tensor3 K) : T.cycle.cycle.cycle = T := by
  cases T; rfl

/-- Transposition of the first two modes: `(a, b, c) ↦ (b, a, c)`. -/
@[reducible]
def swap₁₂ (T : Tensor3 K) : Tensor3 K where
  dim₁ := T.dim₂
  dim₂ := T.dim₁
  dim₃ := T.dim₃
  entry j i k := T.entry i j k

@[simp] theorem swap₁₂_dim₁ (T : Tensor3 K) : T.swap₁₂.dim₁ = T.dim₂ := rfl
@[simp] theorem swap₁₂_dim₂ (T : Tensor3 K) : T.swap₁₂.dim₂ = T.dim₁ := rfl
@[simp] theorem swap₁₂_dim₃ (T : Tensor3 K) : T.swap₁₂.dim₃ = T.dim₃ := rfl
@[simp] theorem swap₁₂_entry (T : Tensor3 K) (j i k) : T.swap₁₂.entry j i k = T.entry i j k := rfl

@[simp]
theorem swap₁₂_swap₁₂ (T : Tensor3 K) : T.swap₁₂.swap₁₂ = T := by
  cases T; rfl

end Basic

section Algebra

variable {K : Type*} [CommSemiring K]

/-- Action of a triple of linear maps `(A, B, C)` on a 3-tensor `T`:
`(A ⊗ B ⊗ C) · T`. -/
@[reducible]
def act {a' b' c' : ℕ} (T : Tensor3 K)
    (A : Matrix (Fin a') (Fin T.dim₁) K)
    (B : Matrix (Fin b') (Fin T.dim₂) K)
    (C : Matrix (Fin c') (Fin T.dim₃) K) : Tensor3 K where
  dim₁ := a'
  dim₂ := b'
  dim₃ := c'
  entry i' j' k' :=
    ∑ i : Fin T.dim₁, ∑ j : Fin T.dim₂, ∑ k : Fin T.dim₃,
      A i' i * B j' j * C k' k * T.entry i j k

@[simp] theorem act_dim₁ {a' b' c' : ℕ} (T : Tensor3 K)
    (A : Matrix (Fin a') (Fin T.dim₁) K)
    (B : Matrix (Fin b') (Fin T.dim₂) K)
    (C : Matrix (Fin c') (Fin T.dim₃) K) : (T.act A B C).dim₁ = a' := rfl

@[simp] theorem act_dim₂ {a' b' c' : ℕ} (T : Tensor3 K)
    (A : Matrix (Fin a') (Fin T.dim₁) K)
    (B : Matrix (Fin b') (Fin T.dim₂) K)
    (C : Matrix (Fin c') (Fin T.dim₃) K) : (T.act A B C).dim₂ = b' := rfl

@[simp] theorem act_dim₃ {a' b' c' : ℕ} (T : Tensor3 K)
    (A : Matrix (Fin a') (Fin T.dim₁) K)
    (B : Matrix (Fin b') (Fin T.dim₂) K)
    (C : Matrix (Fin c') (Fin T.dim₃) K) : (T.act A B C).dim₃ = c' := rfl

@[simp] theorem act_entry {a' b' c' : ℕ} (T : Tensor3 K)
    (A : Matrix (Fin a') (Fin T.dim₁) K)
    (B : Matrix (Fin b') (Fin T.dim₂) K)
    (C : Matrix (Fin c') (Fin T.dim₃) K) (i' j' k') :
    (T.act A B C).entry i' j' k' =
      ∑ i : Fin T.dim₁, ∑ j : Fin T.dim₂, ∑ k : Fin T.dim₃,
        A i' i * B j' j * C k' k * T.entry i j k := rfl

/-- Identity matrices act trivially on a tensor. -/
theorem act_one (T : Tensor3 K) :
    T.act (1 : Matrix (Fin T.dim₁) (Fin T.dim₁) K)
      (1 : Matrix (Fin T.dim₂) (Fin T.dim₂) K)
      (1 : Matrix (Fin T.dim₃) (Fin T.dim₃) K) = T := by
  refine ext_mk fun i' j' k' => ?_
  rw [Fintype.sum_eq_single i' (fun i hi => by simp [Matrix.one_apply_ne' hi])]
  rw [Fintype.sum_eq_single j' (fun j hj => by simp [Matrix.one_apply_ne' hj])]
  rw [Fintype.sum_eq_single k' (fun k hk => by simp [Matrix.one_apply_ne' hk])]
  simp

/-- Composition of tensor actions corresponds to matrix multiplication in each mode. -/
theorem act_act {a' b' c' a'' b'' c'' : ℕ} (T : Tensor3 K)
    (A : Matrix (Fin a') (Fin T.dim₁) K)
    (B : Matrix (Fin b') (Fin T.dim₂) K)
    (C : Matrix (Fin c') (Fin T.dim₃) K)
    (A' : Matrix (Fin a'') (Fin a') K)
    (B' : Matrix (Fin b'') (Fin b') K)
    (C' : Matrix (Fin c'') (Fin c') K) :
    (T.act A B C).act A' B' C' = T.act (A' * A) (B' * B) (C' * C) := by
  refine ext_mk fun i'' j'' k'' => ?_
  dsimp only [act]
  simp only [Matrix.mul_apply]
  have hL :
      (∑ i' : Fin a', ∑ j' : Fin b', ∑ k' : Fin c',
          A' i'' i' * B' j'' j' * C' k'' k' *
            ∑ i : Fin T.dim₁, ∑ j : Fin T.dim₂, ∑ k : Fin T.dim₃,
              A i' i * B j' j * C k' k * T.entry i j k) =
      ∑ p : Fin a' × Fin b' × Fin c',
        ∑ q : Fin T.dim₁ × Fin T.dim₂ × Fin T.dim₃,
          (A' i'' p.1 * B' j'' p.2.1 * C' k'' p.2.2) *
            (A p.1 q.1 * B p.2.1 q.2.1 * C p.2.2 q.2.2 * T.entry q.1 q.2.1 q.2.2) := by
    simp_rw [Finset.mul_sum, Fintype.sum_prod_type]
  have hR :
      (∑ i : Fin T.dim₁, ∑ j : Fin T.dim₂, ∑ k : Fin T.dim₃,
          (∑ i' : Fin a', A' i'' i' * A i' i) * (∑ j' : Fin b', B' j'' j' * B j' j) *
            (∑ k' : Fin c', C' k'' k' * C k' k) * T.entry i j k) =
      ∑ q : Fin T.dim₁ × Fin T.dim₂ × Fin T.dim₃,
        ∑ p : Fin a' × Fin b' × Fin c',
          (A' i'' p.1 * B' j'' p.2.1 * C' k'' p.2.2) *
            (A p.1 q.1 * B p.2.1 q.2.1 * C p.2.2 q.2.2 * T.entry q.1 q.2.1 q.2.2) := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hmul3 :
        (∑ i' : Fin a', A' i'' i' * A i' i) * (∑ j' : Fin b', B' j'' j' * B j' j) *
          (∑ k' : Fin c', C' k'' k' * C k' k) =
        ∑ i' : Fin a', ∑ j' : Fin b', ∑ k' : Fin c',
          (A' i'' i' * A i' i) * (B' j'' j' * B j' j) * (C' k'' k' * C k' k) := by
      calc
        _ = (∑ i' : Fin a', ∑ j' : Fin b', (A' i'' i' * A i' i) * (B' j'' j' * B j' j)) *
              (∑ k' : Fin c', C' k'' k' * C k' k) := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        _ = _ := by
            rw [Finset.sum_mul]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hmul3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  rw [hL, hR, Finset.sum_comm]

theorem cycle_act {a' b' c' : ℕ} (T : Tensor3 K)
    (A : Matrix (Fin a') (Fin T.dim₁) K)
    (B : Matrix (Fin b') (Fin T.dim₂) K)
    (C : Matrix (Fin c') (Fin T.dim₃) K) :
    (T.act A B C).cycle = T.cycle.act B C A := by
  refine ext_mk fun j' k' i' => ?_
  dsimp only [cycle, act]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem swap₁₂_act {a' b' c' : ℕ} (T : Tensor3 K)
    (A : Matrix (Fin a') (Fin T.dim₁) K)
    (B : Matrix (Fin b') (Fin T.dim₂) K)
    (C : Matrix (Fin c') (Fin T.dim₃) K) :
    (T.act A B C).swap₁₂ = T.swap₁₂.act B A C := by
  refine ext_mk fun j' i' k' => ?_
  dsimp only [swap₁₂, act]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### Strassen's restriction preorder -/

/-- Strassen's restriction relation: `S ≤ T` iff `S = (A ⊗ B ⊗ C) · T` for some linear maps
`A, B, C` of matching dimensions. -/
def Restrict (S T : Tensor3 K) : Prop :=
  ∃ (A : Matrix (Fin S.dim₁) (Fin T.dim₁) K)
    (B : Matrix (Fin S.dim₂) (Fin T.dim₂) K)
    (C : Matrix (Fin S.dim₃) (Fin T.dim₃) K),
    T.act A B C = S

instance : Preorder (Tensor3 K) where
  le := Restrict
  le_refl T := ⟨1, 1, 1, act_one T⟩
  le_trans R S T := by
    rintro ⟨A', B', C', hRS⟩ ⟨A, B, C, hST⟩
    refine ⟨A' * A, B' * B, C' * C, ?_⟩
    rw [← act_act]
    refine ext_mk fun i j k => ?_
    have h1 := entry_eq_of_eq_mk hRS i j k
    rw [← h1]
    dsimp only [act]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
      Finset.sum_congr rfl fun k' _ => ?_
    rw [entry_eq_of_eq_mk hST i' j' k']

theorem le_iff_exists_act {S T : Tensor3 K} :
    S ≤ T ↔
      ∃ (A : Matrix (Fin S.dim₁) (Fin T.dim₁) K)
        (B : Matrix (Fin S.dim₂) (Fin T.dim₂) K)
        (C : Matrix (Fin S.dim₃) (Fin T.dim₃) K),
        T.act A B C = S := Iff.rfl

theorem act_le {a' b' c' : ℕ} (T : Tensor3 K)
    (A : Matrix (Fin a') (Fin T.dim₁) K)
    (B : Matrix (Fin b') (Fin T.dim₂) K)
    (C : Matrix (Fin c') (Fin T.dim₃) K) :
    T.act A B C ≤ T :=
  ⟨A, B, C, rfl⟩

/-- Restriction equivalence: `S ≅ₜ T` iff `S ≤ T` and `T ≤ S`. -/
def ResEquiv (S T : Tensor3 K) : Prop := S ≤ T ∧ T ≤ S

scoped[TensorSpectrum] infix:50 " ≅ₜ " => Tensor3.ResEquiv

open scoped TensorSpectrum

@[refl, simp] theorem ResEquiv.refl (T : Tensor3 K) : T ≅ₜ T := ⟨le_rfl, le_rfl⟩
@[symm] theorem ResEquiv.symm {S T : Tensor3 K} (h : S ≅ₜ T) : T ≅ₜ S := ⟨h.2, h.1⟩
@[trans] theorem ResEquiv.trans {R S T : Tensor3 K} (h₁ : R ≅ₜ S) (h₂ : S ≅ₜ T) : R ≅ₜ T :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

instance : Trans (ResEquiv (K := K)) ResEquiv ResEquiv where
  trans := ResEquiv.trans

theorem ResEquiv.of_eq {S T : Tensor3 K} (h : S = T) : S ≅ₜ T := h ▸ ResEquiv.refl S

/-- Setoid of restriction equivalence on `Tensor3 K`. -/
def equivSetoid (K : Type*) [CommSemiring K] : Setoid (Tensor3 K) where
  r := ResEquiv
  iseqv := ⟨ResEquiv.refl, ResEquiv.symm, ResEquiv.trans⟩

theorem cycle_mono {S T : Tensor3 K} (h : S ≤ T) : S.cycle ≤ T.cycle := by
  rcases h with ⟨A, B, C, hS⟩
  refine ⟨B, C, A, ?_⟩
  rw [← cycle_act T A B C]
  exact congrArg cycle hS

theorem cycle_le_cycle_iff {S T : Tensor3 K} : S.cycle ≤ T.cycle ↔ S ≤ T := by
  refine ⟨fun h => ?_, cycle_mono⟩
  have := cycle_mono (cycle_mono h)
  simpa only [cycle_cycle_cycle] using this

theorem cycle_congr {S T : Tensor3 K} (h : S ≅ₜ T) : S.cycle ≅ₜ T.cycle :=
  ⟨cycle_mono h.1, cycle_mono h.2⟩

theorem swap₁₂_mono {S T : Tensor3 K} (h : S ≤ T) : S.swap₁₂ ≤ T.swap₁₂ := by
  rcases h with ⟨A, B, C, hS⟩
  refine ⟨B, A, C, ?_⟩
  rw [← swap₁₂_act T A B C]
  exact congrArg swap₁₂ hS

theorem swap₁₂_le_swap₁₂_iff {S T : Tensor3 K} : S.swap₁₂ ≤ T.swap₁₂ ↔ S ≤ T := by
  refine ⟨fun h => ?_, swap₁₂_mono⟩
  have := swap₁₂_mono h
  simpa only [swap₁₂_swap₁₂] using this

/-! ### Selection / reindexing matrices -/

/-- The `m × n` selection matrix associated to a map `f : Fin m → Fin n`,
putting `1` at `(i', f i')` and `0` elsewhere. -/
def selectMatrix {m n : ℕ} (f : Fin m → Fin n) : Matrix (Fin m) (Fin n) K :=
  fun i' i => if i = f i' then 1 else 0

@[simp]
theorem act_selectMatrix {a' b' c' : ℕ} (T : Tensor3 K)
    (f₁ : Fin a' → Fin T.dim₁) (f₂ : Fin b' → Fin T.dim₂) (f₃ : Fin c' → Fin T.dim₃)
    (i' j' k') :
    (T.act (selectMatrix f₁) (selectMatrix f₂) (selectMatrix f₃)).entry i' j' k' =
      T.entry (f₁ i') (f₂ j') (f₃ k') := by
  simp only [selectMatrix]
  rw [Fintype.sum_eq_single (f₁ i') (fun i hi => by simp [hi])]
  rw [Fintype.sum_eq_single (f₂ j') (fun j hj => by simp [hj])]
  rw [Fintype.sum_eq_single (f₃ k') (fun k hk => by simp [hk])]
  simp

/-- If `S` is obtained from `T` by pulling back indices along any triple of maps
`(f₁, f₂, f₃)`, then `S ≤ T`. -/
theorem restrict_of_fun {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    {eS : Fin a₁ → Fin b₁ → Fin c₁ → K}
    {eT : Fin a₂ → Fin b₂ → Fin c₂ → K}
    (f₁ : Fin a₁ → Fin a₂) (f₂ : Fin b₁ → Fin b₂) (f₃ : Fin c₁ → Fin c₂)
    (h : ∀ i j k, eS i j k = eT (f₁ i) (f₂ j) (f₃ k)) :
    (Tensor3.mk a₁ b₁ c₁ eS : Tensor3 K) ≤ Tensor3.mk a₂ b₂ c₂ eT := by
  refine ⟨selectMatrix f₁, selectMatrix f₂, selectMatrix f₃, ?_⟩
  refine ext_mk fun i j k => ?_
  have hs := act_selectMatrix (Tensor3.mk a₂ b₂ c₂ eT) f₁ f₂ f₃ i j k
  exact hs.trans (h i j k).symm

/-- If `S` and `T` agree up to a triple of index bijections, then `S ≅ₜ T`. -/
theorem equiv_of_equiv {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    {eS : Fin a₁ → Fin b₁ → Fin c₁ → K}
    {eT : Fin a₂ → Fin b₂ → Fin c₂ → K}
    (e₁ : Fin a₁ ≃ Fin a₂) (e₂ : Fin b₁ ≃ Fin b₂) (e₃ : Fin c₁ ≃ Fin c₂)
    (h : ∀ i j k, eS i j k = eT (e₁ i) (e₂ j) (e₃ k)) :
    (Tensor3.mk a₁ b₁ c₁ eS : Tensor3 K) ≅ₜ Tensor3.mk a₂ b₂ c₂ eT := by
  refine ⟨restrict_of_fun e₁ e₂ e₃ h, restrict_of_fun e₁.symm e₂.symm e₃.symm ?_⟩
  intro i j k
  simpa using (h (e₁.symm i) (e₂.symm j) (e₃.symm k)).symm

/-! ### Direct sum, Kronecker product, unit tensors, and tensor powers -/

/-- Direct sum `T ⊕ₜ S` of two 3-tensors. -/
@[reducible]
def directSum (T S : Tensor3 K) : Tensor3 K where
  dim₁ := T.dim₁ + S.dim₁
  dim₂ := T.dim₂ + S.dim₂
  dim₃ := T.dim₃ + S.dim₃
  entry i j k :=
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j, finSumFinEquiv.symm k with
    | Sum.inl i₁, Sum.inl j₁, Sum.inl k₁ => T.entry i₁ j₁ k₁
    | Sum.inr i₂, Sum.inr j₂, Sum.inr k₂ => S.entry i₂ j₂ k₂
    | _, _, _ => 0

scoped[TensorSpectrum] infixl:65 " ⊕ₜ " => Tensor3.directSum

@[simp] theorem directSum_dim₁ (T S : Tensor3 K) : (T ⊕ₜ S).dim₁ = T.dim₁ + S.dim₁ := rfl
@[simp] theorem directSum_dim₂ (T S : Tensor3 K) : (T ⊕ₜ S).dim₂ = T.dim₂ + S.dim₂ := rfl
@[simp] theorem directSum_dim₃ (T S : Tensor3 K) : (T ⊕ₜ S).dim₃ = T.dim₃ + S.dim₃ := rfl

@[simp]
theorem directSum_entry_inl (T S : Tensor3 K) (i : Fin T.dim₁) (j : Fin T.dim₂) (k : Fin T.dim₃) :
    (T ⊕ₜ S).entry (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
      (finSumFinEquiv (Sum.inl k)) = T.entry i j k := by
  simp

@[simp]
theorem directSum_entry_inr (T S : Tensor3 K) (i : Fin S.dim₁) (j : Fin S.dim₂) (k : Fin S.dim₃) :
    (T ⊕ₜ S).entry (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
      (finSumFinEquiv (Sum.inr k)) = S.entry i j k := by
  simp

/-- Kronecker (tensor) product `T ⊠ₜ S` of two 3-tensors. -/
@[reducible]
def kron (T S : Tensor3 K) : Tensor3 K where
  dim₁ := T.dim₁ * S.dim₁
  dim₂ := T.dim₂ * S.dim₂
  dim₃ := T.dim₃ * S.dim₃
  entry i j k :=
    T.entry (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 *
    S.entry (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2

scoped[TensorSpectrum] infixl:70 " ⊠ₜ " => Tensor3.kron

@[simp] theorem kron_dim₁ (T S : Tensor3 K) : (T ⊠ₜ S).dim₁ = T.dim₁ * S.dim₁ := rfl
@[simp] theorem kron_dim₂ (T S : Tensor3 K) : (T ⊠ₜ S).dim₂ = T.dim₂ * S.dim₂ := rfl
@[simp] theorem kron_dim₃ (T S : Tensor3 K) : (T ⊠ₜ S).dim₃ = T.dim₃ * S.dim₃ := rfl

@[simp]
theorem kron_entry_pair (T S : Tensor3 K)
    (i₁ : Fin T.dim₁) (i₂ : Fin S.dim₁)
    (j₁ : Fin T.dim₂) (j₂ : Fin S.dim₂)
    (k₁ : Fin T.dim₃) (k₂ : Fin S.dim₃) :
    (T ⊠ₜ S).entry (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))
      (finProdFinEquiv (k₁, k₂)) = T.entry i₁ j₁ k₁ * S.entry i₂ j₂ k₂ := by
  simp

/-- The unit (diagonal / GHZ) tensor `⟨r⟩ₜ = ∑_{i < r} e_i ⊗ e_i ⊗ e_i`. -/
@[reducible]
def unitTensor (r : ℕ) : Tensor3 K where
  dim₁ := r
  dim₂ := r
  dim₃ := r
  entry i j k := if i = j ∧ j = k then 1 else 0

scoped[TensorSpectrum] notation "⟨" r "⟩ₜ" => Tensor3.unitTensor r

@[simp] theorem unitTensor_dim₁ (r : ℕ) : (⟨r⟩ₜ : Tensor3 K).dim₁ = r := rfl
@[simp] theorem unitTensor_dim₂ (r : ℕ) : (⟨r⟩ₜ : Tensor3 K).dim₂ = r := rfl
@[simp] theorem unitTensor_dim₃ (r : ℕ) : (⟨r⟩ₜ : Tensor3 K).dim₃ = r := rfl
@[simp] theorem unitTensor_entry (r : ℕ) (i j k : Fin r) :
    (⟨r⟩ₜ : Tensor3 K).entry i j k = if i = j ∧ j = k then 1 else 0 := rfl

/-- Tensor (Kronecker) power `T^{⊠n}`, defined with `tpow T 0 = ⟨1⟩ₜ` and
`tpow T (n + 1) = tpow T n ⊠ₜ T` so `(T.tpow n).dimᵢ = T.dimᵢ ^ n` definitionally. -/
def tpow (T : Tensor3 K) : ℕ → Tensor3 K
  | 0 => ⟨1⟩ₜ
  | n + 1 => tpow T n ⊠ₜ T

@[simp] theorem tpow_zero (T : Tensor3 K) : T.tpow 0 = ⟨1⟩ₜ := rfl
@[simp] theorem tpow_succ (T : Tensor3 K) (n : ℕ) : T.tpow (n + 1) = T.tpow n ⊠ₜ T := rfl
@[simp] theorem tpow_dim₁ (T : Tensor3 K) (n : ℕ) : (T.tpow n).dim₁ = T.dim₁ ^ n := by
  induction n <;> simp [pow_succ, *]
@[simp] theorem tpow_dim₂ (T : Tensor3 K) (n : ℕ) : (T.tpow n).dim₂ = T.dim₂ ^ n := by
  induction n <;> simp [pow_succ, *]
@[simp] theorem tpow_dim₃ (T : Tensor3 K) (n : ℕ) : (T.tpow n).dim₃ = T.dim₃ ^ n := by
  induction n <;> simp [pow_succ, *]

/-! ### Unit tensor arithmetic -/

theorem unitTensor_add (r s : ℕ) :
    (⟨r⟩ₜ : Tensor3 K) ⊕ₜ ⟨s⟩ₜ = ⟨r + s⟩ₜ := by
  refine ext_mk fun i j k => ?_
  dsimp only [directSum, unitTensor]
  cases hi : finSumFinEquiv.symm i with
  | inl i₁ =>
    cases hj : finSumFinEquiv.symm j with
    | inl j₁ =>
      cases hk : finSumFinEquiv.symm k with
      | inl k₁ =>
        have hiff : (i₁ = j₁ ∧ j₁ = k₁) ↔ (i = j ∧ j = k) := by
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨finSumFinEquiv.symm.injective (hi.trans hj.symm),
              finSumFinEquiv.symm.injective (hj.trans hk.symm)⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨Sum.inl.inj (hi.symm.trans hj), Sum.inl.inj (hj.symm.trans hk)⟩
        simp [hiff]
      | inr k₂ =>
        have hjk : j ≠ k := fun h => by rw [h, hk] at hj; cases hj
        simp [hjk]
    | inr j₂ =>
      have hij : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
      simp [hij]
  | inr i₂ =>
    cases hj : finSumFinEquiv.symm j with
    | inl j₁ =>
      have hij : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
      simp [hij]
    | inr j₂ =>
      cases hk : finSumFinEquiv.symm k with
      | inl k₁ =>
        have hjk : j ≠ k := fun h => by rw [h, hk] at hj; cases hj
        simp [hjk]
      | inr k₂ =>
        have hiff : (i₂ = j₂ ∧ j₂ = k₂) ↔ (i = j ∧ j = k) := by
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨finSumFinEquiv.symm.injective (hi.trans hj.symm),
              finSumFinEquiv.symm.injective (hj.trans hk.symm)⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨Sum.inr.inj (hi.symm.trans hj), Sum.inr.inj (hj.symm.trans hk)⟩
        simp [hiff]

theorem unitTensor_add_equiv (r s : ℕ) :
    (⟨r⟩ₜ : Tensor3 K) ⊕ₜ ⟨s⟩ₜ ≅ₜ ⟨r + s⟩ₜ :=
  ResEquiv.of_eq (unitTensor_add r s)

theorem unitTensor_mul (r s : ℕ) :
    (⟨r⟩ₜ : Tensor3 K) ⊠ₜ ⟨s⟩ₜ = ⟨r * s⟩ₜ := by
  refine ext_mk fun i j k => ?_
  dsimp only [kron, unitTensor]
  have hiff :
      ((finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
        (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm k).1) ∧
      ((finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 ∧
        (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm k).2) ↔
      (i = j ∧ j = k) := by
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨finProdFinEquiv.symm.injective (Prod.ext h1 h3),
        finProdFinEquiv.symm.injective (Prod.ext h2 h4)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  by_cases h : i = j ∧ j = k
  · have ⟨hl, hr⟩ := hiff.mpr h
    rw [ite_eq_left h, ite_eq_left hl, ite_eq_left hr, mul_one]
  · have hnot : ¬(((finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
        (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm k).1) ∧
      ((finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 ∧
        (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm k).2)) :=
      fun hp => h (hiff.mp hp)
    rw [ite_eq_right h]
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
        (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm k).1
    · have h2 : ¬((finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 ∧
          (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm k).2) := fun h2 => hnot ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem unitTensor_mul_equiv (r s : ℕ) :
    (⟨r⟩ₜ : Tensor3 K) ⊠ₜ ⟨s⟩ₜ ≅ₜ ⟨r * s⟩ₜ :=
  ResEquiv.of_eq (unitTensor_mul r s)

theorem unitTensor_tpow (r n : ℕ) :
    (⟨r⟩ₜ : Tensor3 K).tpow n = ⟨r ^ n⟩ₜ := by
  induction n with
  | zero => simp [tpow]
  | succ n ih =>
    rw [tpow_succ, ih, unitTensor_mul, pow_succ]

theorem unitTensor_le_of_le {r s : ℕ} (h : r ≤ s) :
    (⟨r⟩ₜ : Tensor3 K) ≤ ⟨s⟩ₜ := by
  refine restrict_of_fun (Fin.castLE h) (Fin.castLE h) (Fin.castLE h) fun i j k => ?_
  by_cases h1 : i = j <;> by_cases h2 : j = k
  · subst h1; subst h2; simp
  · have h2' : Fin.castLE h j ≠ Fin.castLE h k := fun hc => h2 (Fin.ext (by simpa [Fin.ext_iff] using hc))
    rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
  · have h1' : Fin.castLE h i ≠ Fin.castLE h j := fun hc => h1 (Fin.ext (by simpa [Fin.ext_iff] using hc))
    rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
  · have h1' : Fin.castLE h i ≠ Fin.castLE h j := fun hc => h1 (Fin.ext (by simpa [Fin.ext_iff] using hc))
    rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]

/-! ### Interaction with `cycle` and `swap₁₂` -/

theorem cycle_directSum (T S : Tensor3 K) : (T ⊕ₜ S).cycle = T.cycle ⊕ₜ S.cycle := by
  refine ext_mk fun j k i => ?_
  dsimp only [cycle, directSum]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> cases finSumFinEquiv.symm k <;> rfl

theorem cycle_kron (T S : Tensor3 K) : (T ⊠ₜ S).cycle = T.cycle ⊠ₜ S.cycle :=
  ext_mk fun _ _ _ => rfl

theorem cycle_unitTensor (r : ℕ) : (⟨r⟩ₜ : Tensor3 K).cycle = ⟨r⟩ₜ := by
  refine ext_mk fun j k i => ?_
  dsimp only [cycle, unitTensor]
  have hiff : (i = j ∧ j = k) ↔ (j = k ∧ k = i) :=
    ⟨fun ⟨h1, h2⟩ => ⟨h2, (h1.trans h2).symm⟩, fun ⟨h1, h2⟩ => ⟨(h1.trans h2).symm, h1⟩⟩
  simp [hiff]

theorem cycle_tpow (T : Tensor3 K) (n : ℕ) : (T.tpow n).cycle = T.cycle.tpow n := by
  induction n with
  | zero => exact cycle_unitTensor 1
  | succ n ih => rw [tpow_succ, cycle_kron, ih, tpow_succ]

/-! ### Monotonicity of direct sum, Kronecker product, and tensor powers -/

theorem le_directSum_left (T S : Tensor3 K) : T ≤ T ⊕ₜ S := by
  refine restrict_of_fun (fun i => finSumFinEquiv (Sum.inl i))
    (fun j => finSumFinEquiv (Sum.inl j)) (fun k => finSumFinEquiv (Sum.inl k)) fun i j k => ?_
  exact (directSum_entry_inl T S i j k).symm

theorem le_directSum_right (T S : Tensor3 K) : S ≤ T ⊕ₜ S := by
  refine restrict_of_fun (fun i => finSumFinEquiv (Sum.inr i))
    (fun j => finSumFinEquiv (Sum.inr j)) (fun k => finSumFinEquiv (Sum.inr k)) fun i j k => ?_
  exact (directSum_entry_inr T S i j k).symm

/-- Block-diagonal direct sum of two matrices over `Fin` types. -/
def blockSumMatrix {m₁ n₁ m₂ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n₁) K) (A₂ : Matrix (Fin m₂) (Fin n₂) K) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) K :=
  (Matrix.fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv

theorem directSum_act {a₁' b₁' c₁' a₂' b₂' c₂' : ℕ} (T₁ T₂ : Tensor3 K)
    (A₁ : Matrix (Fin a₁') (Fin T₁.dim₁) K)
    (B₁ : Matrix (Fin b₁') (Fin T₁.dim₂) K)
    (C₁ : Matrix (Fin c₁') (Fin T₁.dim₃) K)
    (A₂ : Matrix (Fin a₂') (Fin T₂.dim₁) K)
    (B₂ : Matrix (Fin b₂') (Fin T₂.dim₂) K)
    (C₂ : Matrix (Fin c₂') (Fin T₂.dim₃) K) :
    (T₁ ⊕ₜ T₂).act (blockSumMatrix A₁ A₂) (blockSumMatrix B₁ B₂) (blockSumMatrix C₁ C₂) =
      T₁.act A₁ B₁ C₁ ⊕ₜ T₂.act A₂ B₂ C₂ := by
  refine ext_mk fun i' j' k' => ?_
  dsimp only [act]
  have hrew :
      (∑ i : Fin (T₁.dim₁ + T₂.dim₁), ∑ j : Fin (T₁.dim₂ + T₂.dim₂),
        ∑ k : Fin (T₁.dim₃ + T₂.dim₃),
          blockSumMatrix A₁ A₂ i' i * blockSumMatrix B₁ B₂ j' j *
            blockSumMatrix C₁ C₂ k' k * (T₁ ⊕ₜ T₂).entry i j k) =
      ∑ i : Fin T₁.dim₁ ⊕ Fin T₂.dim₁, ∑ j : Fin T₁.dim₂ ⊕ Fin T₂.dim₂,
        ∑ k : Fin T₁.dim₃ ⊕ Fin T₂.dim₃,
          blockSumMatrix A₁ A₂ i' (finSumFinEquiv i) *
            blockSumMatrix B₁ B₂ j' (finSumFinEquiv j) *
            blockSumMatrix C₁ C₂ k' (finSumFinEquiv k) *
            (T₁ ⊕ₜ T₂).entry (finSumFinEquiv i) (finSumFinEquiv j) (finSumFinEquiv k) := by
    symm
    refine Fintype.sum_equiv finSumFinEquiv _ _ fun i => ?_
    refine Fintype.sum_equiv finSumFinEquiv _ _ fun j => ?_
    refine Fintype.sum_equiv finSumFinEquiv _ _ fun k => rfl
  rw [hrew]
  simp only [Fintype.sum_sum_type, blockSumMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i' <;> cases finSumFinEquiv.symm j' <;> cases finSumFinEquiv.symm k' <;>
    simp [Matrix.fromBlocks]

/-- Direct sum is monotone with respect to restriction. -/
theorem directSum_mono {S₁ T₁ S₂ T₂ : Tensor3 K} (h₁ : S₁ ≤ T₁) (h₂ : S₂ ≤ T₂) :
    S₁ ⊕ₜ S₂ ≤ T₁ ⊕ₜ T₂ := by
  rcases h₁ with ⟨A₁, B₁, C₁, hS₁⟩
  rcases h₂ with ⟨A₂, B₂, C₂, hS₂⟩
  refine ⟨blockSumMatrix A₁ A₂, blockSumMatrix B₁ B₂, blockSumMatrix C₁ C₂, ?_⟩
  rw [directSum_act T₁ T₂ A₁ B₁ C₁ A₂ B₂ C₂, hS₁, hS₂]

theorem directSum_congr {S₁ T₁ S₂ T₂ : Tensor3 K} (h₁ : S₁ ≅ₜ T₁) (h₂ : S₂ ≅ₜ T₂) :
    S₁ ⊕ₜ S₂ ≅ₜ T₁ ⊕ₜ T₂ :=
  ⟨directSum_mono h₁.1 h₂.1, directSum_mono h₁.2 h₂.2⟩

/-- Kronecker product of two matrices over `Fin` types, reindexed to `Fin (m₁ * m₂) × Fin (n₁ * n₂)`. -/
def kronMatrix {m₁ n₁ m₂ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n₁) K) (A₂ : Matrix (Fin m₂) (Fin n₂) K) :
    Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) K :=
  (A₁ ⊗ₖ A₂).reindex finProdFinEquiv finProdFinEquiv

theorem kron_act {a₁' b₁' c₁' a₂' b₂' c₂' : ℕ} (T₁ T₂ : Tensor3 K)
    (A₁ : Matrix (Fin a₁') (Fin T₁.dim₁) K)
    (B₁ : Matrix (Fin b₁') (Fin T₁.dim₂) K)
    (C₁ : Matrix (Fin c₁') (Fin T₁.dim₃) K)
    (A₂ : Matrix (Fin a₂') (Fin T₂.dim₁) K)
    (B₂ : Matrix (Fin b₂') (Fin T₂.dim₂) K)
    (C₂ : Matrix (Fin c₂') (Fin T₂.dim₃) K) :
    (T₁ ⊠ₜ T₂).act (kronMatrix A₁ A₂) (kronMatrix B₁ B₂) (kronMatrix C₁ C₂) =
      T₁.act A₁ B₁ C₁ ⊠ₜ T₂.act A₂ B₂ C₂ := by
  refine ext_mk fun i' j' k' => ?_
  dsimp only [act]
  have hrew :
      (∑ i : Fin (T₁.dim₁ * T₂.dim₁), ∑ j : Fin (T₁.dim₂ * T₂.dim₂),
        ∑ k : Fin (T₁.dim₃ * T₂.dim₃),
          kronMatrix A₁ A₂ i' i * kronMatrix B₁ B₂ j' j *
            kronMatrix C₁ C₂ k' k * (T₁ ⊠ₜ T₂).entry i j k) =
      ∑ i : Fin T₁.dim₁ × Fin T₂.dim₁, ∑ j : Fin T₁.dim₂ × Fin T₂.dim₂,
        ∑ k : Fin T₁.dim₃ × Fin T₂.dim₃,
          kronMatrix A₁ A₂ i' (finProdFinEquiv i) *
            kronMatrix B₁ B₂ j' (finProdFinEquiv j) *
            kronMatrix C₁ C₂ k' (finProdFinEquiv k) *
            (T₁ ⊠ₜ T₂).entry (finProdFinEquiv i) (finProdFinEquiv j) (finProdFinEquiv k) := by
    symm
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun i => ?_
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun j => ?_
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun k => rfl
  rw [hrew]
  simp only [kronMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  set p := finProdFinEquiv.symm i'
  set q := finProdFinEquiv.symm j'
  set r := finProdFinEquiv.symm k'
  have hR :
      (∑ i₁, ∑ j₁, ∑ k₁, A₁ p.1 i₁ * B₁ q.1 j₁ * C₁ r.1 k₁ * T₁.entry i₁ j₁ k₁) *
      (∑ i₂, ∑ j₂, ∑ k₂, A₂ p.2 i₂ * B₂ q.2 j₂ * C₂ r.2 k₂ * T₂.entry i₂ j₂ k₂) =
      ∑ x : Fin T₁.dim₁ × Fin T₂.dim₁, ∑ y : Fin T₁.dim₂ × Fin T₂.dim₂,
        ∑ z : Fin T₁.dim₃ × Fin T₂.dim₃,
          A₁ p.1 x.1 * A₂ p.2 x.2 * (B₁ q.1 y.1 * B₂ q.2 y.2) *
            (C₁ r.1 z.1 * C₂ r.2 z.2) * (T₁.entry x.1 y.1 z.1 * T₂.entry x.2 y.2 z.2) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  exact hR.symm

/-- Kronecker product is monotone with respect to restriction. -/
theorem kron_mono {S₁ T₁ S₂ T₂ : Tensor3 K} (h₁ : S₁ ≤ T₁) (h₂ : S₂ ≤ T₂) :
    S₁ ⊠ₜ S₂ ≤ T₁ ⊠ₜ T₂ := by
  rcases h₁ with ⟨A₁, B₁, C₁, hS₁⟩
  rcases h₂ with ⟨A₂, B₂, C₂, hS₂⟩
  refine ⟨kronMatrix A₁ A₂, kronMatrix B₁ B₂, kronMatrix C₁ C₂, ?_⟩
  rw [kron_act T₁ T₂ A₁ B₁ C₁ A₂ B₂ C₂, hS₁, hS₂]

theorem kron_congr {S₁ T₁ S₂ T₂ : Tensor3 K} (h₁ : S₁ ≅ₜ T₁) (h₂ : S₂ ≅ₜ T₂) :
    S₁ ⊠ₜ S₂ ≅ₜ T₁ ⊠ₜ T₂ :=
  ⟨kron_mono h₁.1 h₂.1, kron_mono h₁.2 h₂.2⟩

theorem tpow_mono {S T : Tensor3 K} (h : S ≤ T) (n : ℕ) : S.tpow n ≤ T.tpow n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact kron_mono ih h

theorem tpow_congr {S T : Tensor3 K} (h : S ≅ₜ T) (n : ℕ) : S.tpow n ≅ₜ T.tpow n :=
  ⟨tpow_mono h.1 n, tpow_mono h.2 n⟩

/-! ### Zero and nonzero tensors -/

theorem unitTensor_zero_le (T : Tensor3 K) : (⟨0⟩ₜ : Tensor3 K) ≤ T := by
  refine ⟨0, 0, 0, ?_⟩
  refine ext_mk fun i => Fin.elim0 i

theorem le_unitTensor_zero_iff (T : Tensor3 K) :
    T ≤ (⟨0⟩ₜ : Tensor3 K) ↔ ∀ i j k, T.entry i j k = 0 := by
  constructor
  · rintro ⟨A, B, C, h⟩ i j k
    rw [← entry_eq_of_eq_mk h i j k]
    simp
  · intro h
    refine ⟨0, 0, 0, ?_⟩
    refine ext_mk fun i j k => ?_
    simpa using (h i j k).symm

theorem equiv_unitTensor_zero_iff (T : Tensor3 K) :
    T ≅ₜ (⟨0⟩ₜ : Tensor3 K) ↔ ∀ i j k, T.entry i j k = 0 :=
  ⟨fun h => (le_unitTensor_zero_iff T).mp h.1,
    fun h => ⟨(le_unitTensor_zero_iff T).mpr h, unitTensor_zero_le T⟩⟩

/-- Every tensor `T` restricts from `⟨T.dim₁ * T.dim₂⟩ₜ` (hence tensor rank is always finite). -/
theorem le_unitTensor_mul_dims (T : Tensor3 K) :
    T ≤ ⟨T.dim₁ * T.dim₂⟩ₜ := by
  let A : Matrix (Fin T.dim₁) (Fin (T.dim₁ * T.dim₂)) K :=
    fun i p => if i = (finProdFinEquiv.symm p).1 then 1 else 0
  let B : Matrix (Fin T.dim₂) (Fin (T.dim₁ * T.dim₂)) K :=
    fun j p => if j = (finProdFinEquiv.symm p).2 then 1 else 0
  let C : Matrix (Fin T.dim₃) (Fin (T.dim₁ * T.dim₂)) K :=
    fun k p => T.entry (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 k
  refine ⟨A, B, C, ?_⟩
  refine ext_mk fun i j k => ?_
  dsimp only [act, unitTensor]
  have hcollapse : ∀ p : Fin (T.dim₁ * T.dim₂),
      (∑ q, ∑ r, A i p * B j q * C k r * (if p = q ∧ q = r then (1 : K) else 0)) =
      A i p * B j p * C k p := by
    intro p
    rw [Fintype.sum_eq_single p (fun q hq => by simp [Ne.symm hq])]
    rw [Fintype.sum_eq_single p (fun r hr => by simp [Ne.symm hr])]
    simp
  simp_rw [hcollapse]
  rw [Fintype.sum_eq_single (finProdFinEquiv (i, j))]
  · simp only [A, B, C, Equiv.symm_apply_apply, ite_true, one_mul]
  · intro p hp
    have hne : (finProdFinEquiv.symm p) ≠ (i, j) := fun h =>
      hp (finProdFinEquiv.symm.injective (by simpa using h))
    by_cases h1 : i = (finProdFinEquiv.symm p).1
    · have h2 : j ≠ (finProdFinEquiv.symm p).2 := fun h2 =>
        hne (Prod.ext h1.symm h2.symm)
      simp only [A, B, h2, ite_false, mul_zero, zero_mul]
    · simp only [A, h1, ite_false, zero_mul]

/-! ### Semiring laws up to restriction equivalence `≅ₜ` -/

theorem directSum_comm (T S : Tensor3 K) : T ⊕ₜ S ≅ₜ S ⊕ₜ T := by
  let e₁ : Fin (T.dim₁ + S.dim₁) ≃ Fin (S.dim₁ + T.dim₁) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  let e₂ : Fin (T.dim₂ + S.dim₂) ≃ Fin (S.dim₂ + T.dim₂) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  let e₃ : Fin (T.dim₃ + S.dim₃) ≃ Fin (S.dim₃ + T.dim₃) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine equiv_of_equiv e₁ e₂ e₃ fun i j k => ?_
  dsimp only [e₁, e₂, e₃, Equiv.trans_apply]
  simp only [Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> cases finSumFinEquiv.symm k <;>
    rfl

theorem directSum_assoc (T S U : Tensor3 K) :
    (T ⊕ₜ S) ⊕ₜ U ≅ₜ T ⊕ₜ (S ⊕ₜ U) := by
  let e₁ : Fin ((T.dim₁ + S.dim₁) + U.dim₁) ≃ Fin (T.dim₁ + (S.dim₁ + U.dim₁)) :=
    finSumFinEquiv.symm.trans
      ((finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans
          (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv)))
  let e₂ : Fin ((T.dim₂ + S.dim₂) + U.dim₂) ≃ Fin (T.dim₂ + (S.dim₂ + U.dim₂)) :=
    finSumFinEquiv.symm.trans
      ((finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans
          (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv)))
  let e₃ : Fin ((T.dim₃ + S.dim₃) + U.dim₃) ≃ Fin (T.dim₃ + (S.dim₃ + U.dim₃)) :=
    finSumFinEquiv.symm.trans
      ((finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans
          (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv)))
  refine equiv_of_equiv e₁ e₂ e₃ fun i j k => ?_
  dsimp only [e₁, e₂, e₃, Equiv.trans_apply]
  simp only [Equiv.symm_apply_apply]
  rcases finSumFinEquiv.symm i with i₁ | i₂
  · rcases hi₁ : finSumFinEquiv.symm i₁ with i₁₁ | i₁₂ <;>
    · rcases finSumFinEquiv.symm j with j₁ | j₂
      · rcases hj₁ : finSumFinEquiv.symm j₁ with j₁₁ | j₁₂ <;>
        · rcases finSumFinEquiv.symm k with k₁ | k₂
          · rcases hk₁ : finSumFinEquiv.symm k₁ with k₁₁ | k₁₂ <;>
              simp [hi₁, hj₁, hk₁, Equiv.sumCongr_apply, Equiv.sumAssoc]
          · simp [hi₁, hj₁, Equiv.sumCongr_apply, Equiv.sumAssoc]
      · rcases finSumFinEquiv.symm k with k₁ | k₂
        · rcases hk₁ : finSumFinEquiv.symm k₁ with k₁₁ | k₁₂ <;>
            simp [hi₁, hk₁, Equiv.sumCongr_apply, Equiv.sumAssoc]
        · simp [hi₁, Equiv.sumCongr_apply, Equiv.sumAssoc]
  · rcases finSumFinEquiv.symm j with j₁ | j₂
    · rcases hj₁ : finSumFinEquiv.symm j₁ with j₁₁ | j₁₂ <;>
      · rcases finSumFinEquiv.symm k with k₁ | k₂
        · rcases hk₁ : finSumFinEquiv.symm k₁ with k₁₁ | k₁₂ <;>
            simp [hj₁, hk₁, Equiv.sumCongr_apply, Equiv.sumAssoc]
        · simp [hj₁, Equiv.sumCongr_apply, Equiv.sumAssoc]
    · rcases finSumFinEquiv.symm k with k₁ | k₂
      · rcases hk₁ : finSumFinEquiv.symm k₁ with k₁₁ | k₁₂ <;>
          simp [hk₁, Equiv.sumCongr_apply, Equiv.sumAssoc]
      · simp [Equiv.sumCongr_apply, Equiv.sumAssoc]

theorem directSum_zero (T : Tensor3 K) : T ⊕ₜ ⟨0⟩ₜ ≅ₜ T := by
  let e₁ : Fin (T.dim₁ + 0) ≃ Fin T.dim₁ :=
    finSumFinEquiv.symm.trans (Equiv.sumEmpty (Fin T.dim₁) (Fin 0))
  let e₂ : Fin (T.dim₂ + 0) ≃ Fin T.dim₂ :=
    finSumFinEquiv.symm.trans (Equiv.sumEmpty (Fin T.dim₂) (Fin 0))
  let e₃ : Fin (T.dim₃ + 0) ≃ Fin T.dim₃ :=
    finSumFinEquiv.symm.trans (Equiv.sumEmpty (Fin T.dim₃) (Fin 0))
  refine equiv_of_equiv e₁ e₂ e₃ fun i j k => ?_
  dsimp only [e₁, e₂, e₃, Equiv.trans_apply]
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂; swap; · exact Fin.elim0 i₂
  rcases hj : finSumFinEquiv.symm j with j₁ | j₂; swap; · exact Fin.elim0 j₂
  rcases hk : finSumFinEquiv.symm k with k₁ | k₂; swap; · exact Fin.elim0 k₂
  rfl

theorem zero_directSum (T : Tensor3 K) : ⟨0⟩ₜ ⊕ₜ T ≅ₜ T :=
  (directSum_comm _ _).trans (directSum_zero T)

theorem kron_comm (T S : Tensor3 K) : T ⊠ₜ S ≅ₜ S ⊠ₜ T := by
  let e₁ : Fin (T.dim₁ * S.dim₁) ≃ Fin (S.dim₁ * T.dim₁) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  let e₂ : Fin (T.dim₂ * S.dim₂) ≃ Fin (S.dim₂ * T.dim₂) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  let e₃ : Fin (T.dim₃ * S.dim₃) ≃ Fin (S.dim₃ * T.dim₃) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  refine equiv_of_equiv e₁ e₂ e₃ fun i j k => ?_
  dsimp only [e₁, e₂, e₃, Equiv.trans_apply]
  simp only [Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  exact mul_comm _ _

theorem kron_assoc (T S U : Tensor3 K) :
    (T ⊠ₜ S) ⊠ₜ U ≅ₜ T ⊠ₜ (S ⊠ₜ U) := by
  let e₁ : Fin ((T.dim₁ * S.dim₁) * U.dim₁) ≃ Fin (T.dim₁ * (S.dim₁ * U.dim₁)) :=
    finProdFinEquiv.symm.trans
      ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans
          (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  let e₂ : Fin ((T.dim₂ * S.dim₂) * U.dim₂) ≃ Fin (T.dim₂ * (S.dim₂ * U.dim₂)) :=
    finProdFinEquiv.symm.trans
      ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans
          (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  let e₃ : Fin ((T.dim₃ * S.dim₃) * U.dim₃) ≃ Fin (T.dim₃ * (S.dim₃ * U.dim₃)) :=
    finProdFinEquiv.symm.trans
      ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans
          (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  refine equiv_of_equiv e₁ e₂ e₃ fun i j k => ?_
  dsimp only [e₁, e₂, e₃, Equiv.trans_apply]
  simp only [Equiv.symm_apply_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    Equiv.prodAssoc_apply]
  exact mul_assoc _ _ _

theorem kron_one (T : Tensor3 K) : T ⊠ₜ ⟨1⟩ₜ ≅ₜ T := by
  let e₁ : Fin (T.dim₁ * 1) ≃ Fin T.dim₁ :=
    finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin T.dim₁) (Fin 1))
  let e₂ : Fin (T.dim₂ * 1) ≃ Fin T.dim₂ :=
    finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin T.dim₂) (Fin 1))
  let e₃ : Fin (T.dim₃ * 1) ≃ Fin T.dim₃ :=
    finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin T.dim₃) (Fin 1))
  refine equiv_of_equiv e₁ e₂ e₃ fun i j k => ?_
  dsimp only [e₁, e₂, e₃, Equiv.trans_apply, Equiv.prodUnique_apply]
  have h1 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 := Subsingleton.elim _ _
  have h2 : (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm k).2 := Subsingleton.elim _ _
  simp only [h1, h2, and_self, ite_true, mul_one]

theorem one_kron (T : Tensor3 K) : ⟨1⟩ₜ ⊠ₜ T ≅ₜ T :=
  (kron_comm _ _).trans (kron_one T)

theorem kron_zero (T : Tensor3 K) : T ⊠ₜ ⟨0⟩ₜ ≅ₜ ⟨0⟩ₜ := by
  rw [equiv_unitTensor_zero_iff]
  intro i; exact Fin.elim0 (finProdFinEquiv.symm i).2

theorem zero_kron (T : Tensor3 K) : ⟨0⟩ₜ ⊠ₜ T ≅ₜ ⟨0⟩ₜ :=
  (kron_comm _ _).trans (kron_zero T)

theorem kron_directSum_left (T S U : Tensor3 K) :
    T ⊠ₜ (S ⊕ₜ U) ≅ₜ (T ⊠ₜ S) ⊕ₜ (T ⊠ₜ U) := by
  let e₁ : Fin (T.dim₁ * (S.dim₁ + U.dim₁)) ≃ Fin (T.dim₁ * S.dim₁ + T.dim₁ * U.dim₁) :=
    finProdFinEquiv.symm.trans
      (((Equiv.refl _).prodCongr finSumFinEquiv.symm).trans
        ((Equiv.prodSumDistrib _ _ _).trans
          ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)))
  let e₂ : Fin (T.dim₂ * (S.dim₂ + U.dim₂)) ≃ Fin (T.dim₂ * S.dim₂ + T.dim₂ * U.dim₂) :=
    finProdFinEquiv.symm.trans
      (((Equiv.refl _).prodCongr finSumFinEquiv.symm).trans
        ((Equiv.prodSumDistrib _ _ _).trans
          ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)))
  let e₃ : Fin (T.dim₃ * (S.dim₃ + U.dim₃)) ≃ Fin (T.dim₃ * S.dim₃ + T.dim₃ * U.dim₃) :=
    finProdFinEquiv.symm.trans
      (((Equiv.refl _).prodCongr finSumFinEquiv.symm).trans
        ((Equiv.prodSumDistrib _ _ _).trans
          ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)))
  refine equiv_of_equiv e₁ e₂ e₃ fun i j k => ?_
  dsimp only [e₁, e₂, e₃, Equiv.trans_apply]
  simp only [Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  rcases finProdFinEquiv.symm i with ⟨i₁, i₂⟩
  rcases finProdFinEquiv.symm j with ⟨j₁, j₂⟩
  rcases finProdFinEquiv.symm k with ⟨k₁, k₂⟩
  rcases hi : finSumFinEquiv.symm i₂ with i₂' | i₂' <;>
  rcases hj : finSumFinEquiv.symm j₂ with j₂' | j₂' <;>
  rcases hk : finSumFinEquiv.symm k₂ with k₂' | k₂' <;>
    simp [hi, hj, hk, Equiv.prodSumDistrib]

theorem kron_directSum_right (S U T : Tensor3 K) :
    (S ⊕ₜ U) ⊠ₜ T ≅ₜ (S ⊠ₜ T) ⊕ₜ (U ⊠ₜ T) :=
  (kron_comm _ _).trans ((kron_directSum_left T S U).trans
    (directSum_congr (kron_comm _ _) (kron_comm _ _)))

/-! ### Tensor power laws -/

theorem tpow_one (T : Tensor3 K) : T.tpow 1 ≅ₜ T :=
  one_kron T

theorem tpow_add (T : Tensor3 K) (m n : ℕ) :
    T.tpow (m + n) ≅ₜ T.tpow m ⊠ₜ T.tpow n := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, tpow_zero]
    exact (kron_one _).symm
  | succ n ih =>
    rw [Nat.add_succ, tpow_succ, tpow_succ]
    exact (kron_congr ih (ResEquiv.refl T)).trans (kron_assoc _ _ _)

theorem tpow_mul (T : Tensor3 K) (m n : ℕ) :
    T.tpow (m * n) ≅ₜ (T.tpow m).tpow n := by
  induction n with
  | zero => simp [tpow]
  | succ n ih =>
    rw [Nat.mul_succ, tpow_succ]
    exact (tpow_add T (m * n) m).trans (kron_congr ih (ResEquiv.refl _))

theorem tpow_kron (S T : Tensor3 K) (n : ℕ) :
    (S ⊠ₜ T).tpow n ≅ₜ S.tpow n ⊠ₜ T.tpow n := by
  induction n with
  | zero =>
    simp only [tpow_zero]
    exact (kron_one _).symm
  | succ n ih =>
    simp only [tpow_succ]
    calc
      (S ⊠ₜ T).tpow n ⊠ₜ (S ⊠ₜ T)
        ≅ₜ (S.tpow n ⊠ₜ T.tpow n) ⊠ₜ (S ⊠ₜ T) := kron_congr ih (ResEquiv.refl _)
      _ ≅ₜ S.tpow n ⊠ₜ (T.tpow n ⊠ₜ (S ⊠ₜ T)) := kron_assoc _ _ _
      _ ≅ₜ S.tpow n ⊠ₜ ((T.tpow n ⊠ₜ S) ⊠ₜ T) :=
          kron_congr (ResEquiv.refl _) (kron_assoc _ _ _).symm
      _ ≅ₜ S.tpow n ⊠ₜ ((S ⊠ₜ T.tpow n) ⊠ₜ T) :=
          kron_congr (ResEquiv.refl _) (kron_congr (kron_comm _ _) (ResEquiv.refl _))
      _ ≅ₜ S.tpow n ⊠ₜ (S ⊠ₜ (T.tpow n ⊠ₜ T)) :=
          kron_congr (ResEquiv.refl _) (kron_assoc _ _ _)
      _ ≅ₜ (S.tpow n ⊠ₜ S) ⊠ₜ (T.tpow n ⊠ₜ T) := (kron_assoc _ _ _).symm

end Algebra

section Field

variable {K : Type*} [Field K]

open scoped TensorSpectrum

/-- Every nonzero 3-tensor over a field restricts to `⟨1⟩ₜ`. -/
theorem unitTensor_one_le_of_ne_zero {T : Tensor3 K}
    (h : ∃ i j k, T.entry i j k ≠ 0) :
    (⟨1⟩ₜ : Tensor3 K) ≤ T := by
  rcases h with ⟨i₀, j₀, k₀, hne⟩
  let A : Matrix (Fin 1) (Fin T.dim₁) K := fun _ i => if i = i₀ then (T.entry i₀ j₀ k₀)⁻¹ else 0
  let B : Matrix (Fin 1) (Fin T.dim₂) K := fun _ j => if j = j₀ then 1 else 0
  let C : Matrix (Fin 1) (Fin T.dim₃) K := fun _ k => if k = k₀ then 1 else 0
  refine ⟨A, B, C, ?_⟩
  refine ext_mk fun i j k => ?_
  rw [Fintype.sum_eq_single i₀ (fun i hi => by simp [A, hi])]
  rw [Fintype.sum_eq_single j₀ (fun j hj => by simp [B, hj])]
  rw [Fintype.sum_eq_single k₀ (fun k hk => by simp [C, hk])]
  have hi : i = j := Subsingleton.elim i j
  have hj : j = k := Subsingleton.elim j k
  simp [A, B, C, hi, hj, inv_mul_cancel₀ hne]

/-- Over a field, a tensor power of a nonzero tensor is nonzero. -/
theorem exists_entry_ne_zero_tpow {T : Tensor3 K}
    (h : ∃ i j k, T.entry i j k ≠ 0) (n : ℕ) :
    ∃ i j k, (T.tpow n).entry i j k ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨(0 : Fin 1), (0 : Fin 1), (0 : Fin 1), ?_⟩
    simp
  | succ n ih =>
    rcases ih with ⟨i₁, j₁, k₁, h₁⟩
    rcases h with ⟨i₂, j₂, k₂, h₂⟩
    refine ⟨finProdFinEquiv (i₁, i₂), finProdFinEquiv (j₁, j₂), finProdFinEquiv (k₁, k₂), ?_⟩
    change (T.tpow n ⊠ₜ T).entry (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))
      (finProdFinEquiv (k₁, k₂)) ≠ 0
    rw [kron_entry_pair]
    exact mul_ne_zero h₁ h₂

end Field

end Tensor3

/-! ### Strassen's Preordered Semiring of Tensor Equivalence Classes -/

/-- The quotient of `Tensor3 K` by restriction equivalence `≅ₜ`, forming Strassen's
preordered commutative semiring of 3-tensors over `K`. -/
def TensorQuot (K : Type*) [CommSemiring K] := Quotient (Tensor3.equivSetoid K)

namespace TensorQuot

variable {K : Type*} [CommSemiring K]

open scoped TensorSpectrum

/-- Canonical projection from `Tensor3 K` to `TensorQuot K`. -/
def mk (T : Tensor3 K) : TensorQuot K := Quotient.mk (Tensor3.equivSetoid K) T

theorem mk_eq_iff {S T : Tensor3 K} : mk S = mk T ↔ S ≅ₜ T :=
  Quotient.eq (r := Tensor3.equivSetoid K)

instance : PartialOrder (TensorQuot K) where
  le := Quotient.lift₂ (· ≤ ·) (fun _ _ _ _ h₁ h₂ => propext
    ⟨fun h => h₁.2.trans (h.trans h₂.1), fun h => h₁.1.trans (h.trans h₂.2)⟩)
  le_refl := Quotient.ind fun _ => le_rfl
  le_trans := Quotient.ind fun _ => Quotient.ind fun _ => Quotient.ind fun _ h₁ h₂ => h₁.trans h₂
  le_antisymm := Quotient.ind fun _ => Quotient.ind fun _ h₁ h₂ => Quotient.sound ⟨h₁, h₂⟩

@[simp]
theorem mk_le_mk {S T : Tensor3 K} : mk S ≤ mk T ↔ S ≤ T := Iff.rfl

instance : Zero (TensorQuot K) := ⟨mk ⟨0⟩ₜ⟩
instance : One (TensorQuot K) := ⟨mk ⟨1⟩ₜ⟩

instance : Add (TensorQuot K) :=
  ⟨Quotient.lift₂ (fun S T => mk (S ⊕ₜ T))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (Tensor3.directSum_congr h₁ h₂))⟩

instance : Mul (TensorQuot K) :=
  ⟨Quotient.lift₂ (fun S T => mk (S ⊠ₜ T))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (Tensor3.kron_congr h₁ h₂))⟩

@[simp] theorem mk_zero : mk (⟨0⟩ₜ : Tensor3 K) = 0 := rfl
@[simp] theorem mk_one : mk (⟨1⟩ₜ : Tensor3 K) = 1 := rfl
@[simp] theorem mk_directSum (S T : Tensor3 K) : mk (S ⊕ₜ T) = mk S + mk T := rfl
@[simp] theorem mk_kron (S T : Tensor3 K) : mk (S ⊠ₜ T) = mk S * mk T := rfl

instance : CommSemiring (TensorQuot K) where
  add_assoc := Quotient.ind fun a => Quotient.ind fun b => Quotient.ind fun c =>
    Quotient.sound (Tensor3.directSum_assoc a b c)
  zero_add := Quotient.ind fun a => Quotient.sound (Tensor3.zero_directSum a)
  add_zero := Quotient.ind fun a => Quotient.sound (Tensor3.directSum_zero a)
  add_comm := Quotient.ind fun a => Quotient.ind fun b =>
    Quotient.sound (Tensor3.directSum_comm a b)
  nsmul := nsmulRec
  mul_assoc := Quotient.ind fun a => Quotient.ind fun b => Quotient.ind fun c =>
    Quotient.sound (Tensor3.kron_assoc a b c)
  zero_mul := Quotient.ind fun a => Quotient.sound (Tensor3.zero_kron a)
  mul_zero := Quotient.ind fun a => Quotient.sound (Tensor3.kron_zero a)
  one_mul := Quotient.ind fun a => Quotient.sound (Tensor3.one_kron a)
  mul_one := Quotient.ind fun a => Quotient.sound (Tensor3.kron_one a)
  left_distrib := Quotient.ind fun a => Quotient.ind fun b => Quotient.ind fun c =>
    Quotient.sound (Tensor3.kron_directSum_left a b c)
  right_distrib := Quotient.ind fun a => Quotient.ind fun b => Quotient.ind fun c =>
    Quotient.sound (Tensor3.kron_directSum_right a b c)
  mul_comm := Quotient.ind fun a => Quotient.ind fun b =>
    Quotient.sound (Tensor3.kron_comm a b)
  npow := npowRec

theorem mk_unitTensor (r : ℕ) : mk (⟨r⟩ₜ : Tensor3 K) = (r : TensorQuot K) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.cast_succ, ← ih, ← mk_one, ← mk_directSum, Tensor3.unitTensor_add]

theorem mk_tpow (T : Tensor3 K) (n : ℕ) : mk (T.tpow n) = (mk T) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Tensor3.tpow_succ, mk_kron, ih, pow_succ]

theorem add_le_add {a b c d : TensorQuot K} (h₁ : a ≤ b) (h₂ : c ≤ d) :
    a + c ≤ b + d := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  induction c using Quotient.ind
  induction d using Quotient.ind
  exact Tensor3.directSum_mono h₁ h₂

theorem mul_le_mul {a b c d : TensorQuot K} (h₁ : a ≤ b) (h₂ : c ≤ d) :
    a * c ≤ b * d := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  induction c using Quotient.ind
  induction d using Quotient.ind
  exact Tensor3.kron_mono h₁ h₂

end TensorQuot

end TensorSpectrum
