module

public import TensorSpectrum.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Multi-Party Tensors, Wire Pseudometric, Shared-Label Scaling, and Cut Spectral Points

This file generalizes Layer 1's 3-tensors (`Tensor3 k`) to arbitrary finite party sets `J`
(`MTensor k J`), following Section 2 of OpenAI (Nov 24, 2026),
*Euclidean geometry in the asymptotic spectrum of tensors*.

## Main Definitions
- `MTensor k J`: a `J`-party tensor over `k` with local dimensions `dims : J → ℕ` and
  coefficient array `(∀ j : J, Fin (dims j)) → k`.
- `MTensor.act`, `Preorder (MTensor k J)` (local restriction `≤`), `MTensor.ResEquiv` (`≅ₘ`),
  `MTensor.directSum` (`⊕ₘ`), `MTensor.kron` (`⊠ₘ`), `MTensor.tpow`,
  `MTensor.diagTensor` (`Δ_S(q)`), `MTensor.wire` (`E_{ab}(q) = Δ_{a,b}(q)`), and
  `MTensor.fullDiag` (`Δ_J(q)`).
- `MTensor.place` and `MTensor.placeInFinset`: places an `r`-legged tensor `T : MTensor k (Fin r)`
  at sites `x : Fin r → J` (or `x : Fin r → X` inside a finite support `S : Finset X`) by grouping
  coincident legs and adjoining 1-dimensional spaces at unused sites.
- `MSpectralPoint k J`: a Strassen spectral point on `J`-party tensors over `k`.
- `MSpectralPoint.logPrice`, `MSpectralPoint.diagPrice` (`δ_F(S)`), and
  `MSpectralPoint.wireDist` (`d_F(a, b) = log₂ F(E_{ab}(2))`).

## Main Proved Theorems (Zero `sorry`)
- **Wire pseudometric** (purely from tensor restriction laws, over any field `k`):
  `wireDist_self`, `wireDist_nonneg`, `wireDist_symm`, `wireDist_triangle`
  (via explicit local wire contraction `wire_le_wire_kron_wire : E_{ac}(q) ≤ E_{ab}(q) ⊠ₘ E_{bc}(q)`).
- **Shared-label scaling law**: `logPrice_diagTensor`:
  `H_F(Δ_S(q)) = δ_F(S) * Real.logb 2 q` for every nonempty `S : Finset J` and `q ≥ 1`.
- **Diameter lower bound**: `wireDist_le_diagPrice`: `a ∈ S → b ∈ S → d_F(a, b) ≤ δ_F(S)`.
- **Lipschitz relocation inequality** (Equation 2 of the preprint):
  `abs_logPrice_place_sub_le`:
  `|H_F(T; x) - H_F(T; y)| ≤ ∑ i, d_F(x i, y i) * Real.logb 2 (T.dims i)`.
- **Single-site price**: `logPrice_place_const`: any nonzero tensor placed at a single site
  has log-price `0`.
- **Bipartite cut spectral points**: `MSpectralPoint.ofCut A` proves that bipartite flattening
  rank across any nontrivial cut `A | Aᶜ` is a genuine `MSpectralPoint k J`, with
  `cutRank_diagTensor`, `diagPrice_ofCut`, and
  `wireDist_ofCut : wireDist (ofCut A) a b = if (a ∈ A ↔ b ∈ A) then 0 else 1`.
- **Layer 1 ↔ Layer 2 bridge**: `Tensor3.toMTensor` and `MSpectralPoint.toTensor3SpectralPoint`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators TensorSpectrum

namespace TensorSpectrum

/-- A multi-party tensor over `k` on a party/site index type `J`, with local dimension
`dims j` at each party `j : J`. -/
structure MTensor (k : Type*) (J : Type*) where
  dims : J → ℕ
  entry : (∀ j : J, Fin (dims j)) → k

namespace MTensor

section Basic

variable {k J : Type*}

/-- Extensionality for `MTensor.mk` with identical local dimensions. -/
theorem ext_mk {dims : J → ℕ} {e₁ e₂ : (∀ j : J, Fin (dims j)) → k}
    (h : ∀ x, e₁ x = e₂ x) :
    (MTensor.mk dims e₁ : MTensor k J) = MTensor.mk dims e₂ := by
  congr 1
  funext x
  exact h x

/-- Entry equality extracted from tensor equality with identical dimensions. -/
theorem entry_eq_of_eq_mk {dims : J → ℕ} {e₁ e₂ : (∀ j : J, Fin (dims j)) → k}
    (h : (MTensor.mk dims e₁ : MTensor k J) = MTensor.mk dims e₂)
    (x : ∀ j : J, Fin (dims j)) :
    e₁ x = e₂ x := by
  have he : e₁ = e₂ := by cases h; rfl
  exact congrFun he x

/-- A multi-party tensor is nonzero if it has at least one nonzero coordinate entry. -/
def IsNonzero [Zero k] (T : MTensor k J) : Prop :=
  ∃ x : ∀ j : J, Fin (T.dims j), T.entry x ≠ 0

end Basic

private theorem finSumFinEquiv_getLeft_val {m n : ℕ} (x : Fin (m + n))
    (h : (finSumFinEquiv.symm x).isLeft) :
    ((finSumFinEquiv.symm x).getLeft h).val = x.val := by
  have h1 := congrArg Fin.val (finSumFinEquiv.apply_symm_apply x)
  generalize hs : finSumFinEquiv.symm x = s at h h1 ⊢
  cases s with
  | inl a => simpa [finSumFinEquiv_apply_left] using h1
  | inr b => simp at h

private theorem finSumFinEquiv_getRight_val {m n : ℕ} (x : Fin (m + n))
    (h : (finSumFinEquiv.symm x).isRight) :
    m + ((finSumFinEquiv.symm x).getRight h).val = x.val := by
  have h1 := congrArg Fin.val (finSumFinEquiv.apply_symm_apply x)
  generalize hs : finSumFinEquiv.symm x = s at h h1 ⊢
  cases s with
  | inl a => simp at h
  | inr b => simpa [finSumFinEquiv_apply_right] using h1

private theorem finSumFinEquiv_inl_getLeft {m n : ℕ} (x : Fin (m + n))
    (h : (finSumFinEquiv.symm x).isLeft) :
    finSumFinEquiv (Sum.inl ((finSumFinEquiv.symm x).getLeft h)) = x := by
  have h1 := finSumFinEquiv.apply_symm_apply x
  generalize hs : finSumFinEquiv.symm x = s at h h1 ⊢
  cases s with
  | inl a => exact h1
  | inr b => simp at h

private theorem finSumFinEquiv_inr_getRight {m n : ℕ} (x : Fin (m + n))
    (h : (finSumFinEquiv.symm x).isRight) :
    finSumFinEquiv (Sum.inr ((finSumFinEquiv.symm x).getRight h)) = x := by
  have h1 := finSumFinEquiv.apply_symm_apply x
  generalize hs : finSumFinEquiv.symm x = s at h h1 ⊢
  cases s with
  | inl a => simp at h
  | inr b => exact h1

private theorem getLeft_eq_of_eq_inl {α β : Type*} {s : α ⊕ β} {a : α}
    (h : s = Sum.inl a) (hL : s.isLeft) : s.getLeft hL = a := by
  subst h; rfl

private theorem getRight_eq_of_eq_inr {α β : Type*} {s : α ⊕ β} {b : β}
    (h : s = Sum.inr b) (hR : s.isRight) : s.getRight hR = b := by
  subst h; rfl

private def blockEntry {α β γ δ ρ : Type*} (f : α → γ → ρ) (g : β → δ → ρ) (z : ρ) :
    α ⊕ β → γ ⊕ δ → ρ
  | Sum.inl x, Sum.inl y => f x y
  | Sum.inr x, Sum.inr y => g x y
  | _, _ => z

private theorem blockEntry_inl_left {α β γ δ ρ : Type*} (f : α → γ → ρ) (g : β → δ → ρ) (z : ρ)
    (s : α ⊕ β) (h : s.isLeft) (a : γ) :
    blockEntry f g z s (Sum.inl a) = f (s.getLeft h) a := by
  cases s with
  | inl x => rfl
  | inr y => simp at h

private theorem blockEntry_inr_right {α β γ δ ρ : Type*} (f : α → γ → ρ) (g : β → δ → ρ) (z : ρ)
    (s : α ⊕ β) (h : s.isRight) (b : δ) :
    blockEntry f g z s (Sum.inr b) = g (s.getRight h) b := by
  cases s with
  | inl x => simp at h
  | inr y => rfl

private theorem blockEntry_left_not_left {α β γ δ ρ : Type*}
    (f : α → γ → ρ) (g : β → δ → ρ) (z : ρ)
    (s : α ⊕ β) (h : s.isLeft) (t : γ ⊕ δ) (ht : ¬ t.isLeft) :
    blockEntry f g z s t = z := by
  cases s with
  | inl x =>
    cases t with
    | inl y => simp at ht
    | inr y => rfl
  | inr x => simp at h

private theorem blockEntry_right_not_right {α β γ δ ρ : Type*}
    (f : α → γ → ρ) (g : β → δ → ρ) (z : ρ)
    (s : α ⊕ β) (h : s.isRight) (t : γ ⊕ δ) (ht : ¬ t.isRight) :
    blockEntry f g z s t = z := by
  cases s with
  | inl x => simp at h
  | inr x =>
    cases t with
    | inl y => rfl
    | inr y => simp at ht

section Algebra

variable {k J : Type*} [CommSemiring k] [Fintype J] [DecidableEq J]

/-- Local linear action `(⨂_{j ∈ J} A_j) · T` on a `J`-party tensor. -/
@[reducible]
def act {dims' : J → ℕ} (T : MTensor k J)
    (A : ∀ j : J, Matrix (Fin (dims' j)) (Fin (T.dims j)) k) : MTensor k J where
  dims := dims'
  entry x' :=
    ∑ x : (∀ j : J, Fin (T.dims j)), (∏ j : J, A j (x' j) (x j)) * T.entry x

theorem act_one (T : MTensor k J) :
    T.act (fun j => (1 : Matrix (Fin (T.dims j)) (Fin (T.dims j)) k)) = T := by
  refine ext_mk fun x' => ?_
  dsimp only [act]
  rw [Fintype.sum_eq_single x']
  · simp
  · intro x hx
    have hex : ∃ j : J, x' j ≠ x j := by
      by_contra hall
      push Not at hall
      exact hx (funext fun j => (hall j).symm)
    rcases hex with ⟨j, hj⟩
    have h0 : (∏ i : J, (1 : Matrix (Fin (T.dims i)) (Fin (T.dims i)) k) (x' i) (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
    rw [h0, zero_mul]

theorem act_act {dims' dims'' : J → ℕ} (T : MTensor k J)
    (A : ∀ j : J, Matrix (Fin (dims' j)) (Fin (T.dims j)) k)
    (A' : ∀ j : J, Matrix (Fin (dims'' j)) (Fin (dims' j)) k) :
    (T.act A).act A' = T.act (fun j => A' j * A j) := by
  refine ext_mk fun x'' => ?_
  dsimp only [act]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hprod :
      (∏ j : J, (A' j * A j) (x'' j) (x j)) =
        ∑ x' : (∀ j : J, Fin (dims' j)),
          (∏ j : J, A' j (x'' j) (x' j)) * (∏ j : J, A j (x' j) (x j)) := by
    simp only [Matrix.mul_apply, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [hprod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  ring

/-- Multi-party restriction preorder: `S ≤ T` iff `S = (⨂_{j ∈ J} A_j) · T` for local linear maps `A_j`. -/
def Restrict (S T : MTensor k J) : Prop :=
  ∃ A : ∀ j : J, Matrix (Fin (S.dims j)) (Fin (T.dims j)) k, T.act A = S

instance : Preorder (MTensor k J) where
  le := Restrict
  le_refl T := ⟨fun j => 1, act_one T⟩
  le_trans R S T := by
    rintro ⟨A', hRS⟩ ⟨A, hST⟩
    refine ⟨fun j => A' j * A j, ?_⟩
    rw [← act_act]
    refine ext_mk fun x'' => ?_
    rw [← entry_eq_of_eq_mk hRS x'']
    dsimp only [act]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [entry_eq_of_eq_mk hST x']

/-- Mutual restriction equivalence `S ≅ₘ T`. -/
def ResEquiv (S T : MTensor k J) : Prop := S ≤ T ∧ T ≤ S

scoped[TensorSpectrum] infix:50 " ≅ₘ " => MTensor.ResEquiv

@[refl, simp] theorem ResEquiv.refl (T : MTensor k J) : T ≅ₘ T := ⟨le_rfl, le_rfl⟩
@[symm] theorem ResEquiv.symm {S T : MTensor k J} (h : S ≅ₘ T) : T ≅ₘ S := ⟨h.2, h.1⟩
@[trans] theorem ResEquiv.trans {R S T : MTensor k J} (h₁ : R ≅ₘ S) (h₂ : S ≅ₘ T) : R ≅ₘ T :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

instance : Trans (ResEquiv (k := k) (J := J)) ResEquiv ResEquiv where
  trans := ResEquiv.trans

/-- Pulling back indices along any family of maps `f j : Fin (dims₁ j) → Fin (dims₂ j)`
is a restriction. -/
theorem restrict_of_fun {dims₁ dims₂ : J → ℕ}
    {eS : (∀ j, Fin (dims₁ j)) → k} {eT : (∀ j, Fin (dims₂ j)) → k}
    (f : ∀ j : J, Fin (dims₁ j) → Fin (dims₂ j))
    (h : ∀ x, eS x = eT (fun j => f j (x j))) :
    (MTensor.mk dims₁ eS : MTensor k J) ≤ MTensor.mk dims₂ eT := by
  let A : ∀ j : J, Matrix (Fin (dims₁ j)) (Fin (dims₂ j)) k :=
    fun j i' i => if i = f j i' then 1 else 0
  refine ⟨A, ?_⟩
  refine ext_mk fun x' => ?_
  dsimp only [act]
  rw [Fintype.sum_eq_single (fun j => f j (x' j))]
  · simp [A, h x']
  · intro x hx
    have hex : ∃ j : J, x j ≠ f j (x' j) := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    rcases hex with ⟨j, hj⟩
    have h0 : (∏ i : J, A i (x' i) (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [A, hj])
    rw [h0, zero_mul]

/-- Reindexing each mode by a bijection yields a restriction equivalence. -/
theorem equiv_of_equiv {dims₁ dims₂ : J → ℕ}
    {eS : (∀ j, Fin (dims₁ j)) → k} {eT : (∀ j, Fin (dims₂ j)) → k}
    (e : ∀ j : J, Fin (dims₁ j) ≃ Fin (dims₂ j))
    (h : ∀ x, eS x = eT (fun j => e j (x j))) :
    (MTensor.mk dims₁ eS : MTensor k J) ≅ₘ MTensor.mk dims₂ eT := by
  refine ⟨restrict_of_fun (fun j => e j) h, restrict_of_fun (fun j => (e j).symm) ?_⟩
  intro x
  have hx := h (fun j => (e j).symm (x j))
  have hfun : (fun j => e j ((e j).symm (x j))) = x := funext fun j => (e j).apply_symm_apply _
  rw [hfun] at hx
  exact hx.symm

/-- If a tensor has dimension `0` at some party `j₀`, it restricts to any tensor. -/
theorem le_of_dim_zero (S T : MTensor k J) {j₀ : J} (h0 : S.dims j₀ = 0) : S ≤ T := by
  refine ⟨fun _ => 0, ?_⟩
  refine ext_mk fun x => ?_
  exact Fin.elim0 ((x j₀).cast h0)

/-! ### Direct Sum, Kronecker Product, Powers, Diagonals, and Wires -/

/-- Direct sum `T ⊕ₘ S` of two `J`-party tensors (block-diagonal at every party). -/
@[reducible]
def directSum (T S : MTensor k J) : MTensor k J where
  dims j := T.dims j + S.dims j
  entry x :=
    if hL : ∀ j : J, (finSumFinEquiv.symm (x j)).isLeft then
      T.entry fun j => (finSumFinEquiv.symm (x j)).getLeft (hL j)
    else if hR : ∀ j : J, (finSumFinEquiv.symm (x j)).isRight then
      S.entry fun j => (finSumFinEquiv.symm (x j)).getRight (hR j)
    else 0

scoped[TensorSpectrum] infixl:65 " ⊕ₘ " => MTensor.directSum

/-- Kronecker (tensor) product `T ⊠ₘ S` of two `J`-party tensors. -/
@[reducible]
def kron (T S : MTensor k J) : MTensor k J where
  dims j := T.dims j * S.dims j
  entry x :=
    T.entry (fun j => (finProdFinEquiv.symm (x j)).1) *
    S.entry (fun j => (finProdFinEquiv.symm (x j)).2)

scoped[TensorSpectrum] infixl:70 " ⊠ₘ " => MTensor.kron

/-- Shared-label diagonal tensor `Δ_S(q)` on a subset `S : Finset J` of parties,
with `q`-dimensional spaces at parties in `S` and `1`-dimensional spaces outside `S`. -/
@[reducible]
def diagTensor (S : Finset J) (q : ℕ) : MTensor k J where
  dims j := if j ∈ S then q else 1
  entry x := if ∃ v : Fin q, ∀ j ∈ S, (x j).val = v.val then 1 else 0

/-- Full diagonal tensor `Δ_J(q)` across all parties in `J`. -/
@[reducible]
def fullDiag (q : ℕ) : MTensor k J :=
  diagTensor Finset.univ q

/-- Wire tensor `E_{ab}(q) = Δ_{a,b}(q)` of dimension `q` between sites `a` and `b`. -/
@[reducible]
def wire (a b : J) (q : ℕ) : MTensor k J :=
  diagTensor ({a, b} : Finset J) q

/-- The zero tensor on `J` (`Δ_J(0)`). -/
@[reducible]
def zeroTensor : MTensor k J :=
  fullDiag 0

/-- The unit tensor `1 = Δ_J(1)` on `J`. -/
@[reducible]
def oneTensor : MTensor k J :=
  fullDiag 1

/-- Kronecker power `T.tpow n = T^{⊠ₘ n}`. -/
def tpow (T : MTensor k J) : ℕ → MTensor k J
  | 0 => oneTensor
  | n + 1 => T.tpow n ⊠ₘ T

theorem wire_symm (a b : J) (q : ℕ) :
    (wire a b q : MTensor k J) = wire b a q := by
  simp only [wire, Finset.pair_comm]

theorem zeroTensor_le [Nonempty J] (T : MTensor k J) :
    (zeroTensor : MTensor k J) ≤ T := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact le_of_dim_zero _ T (j₀ := j₀) (by simp)

theorem zeroTensor_directSum_equiv [Nonempty J] :
    (zeroTensor ⊕ₘ zeroTensor : MTensor k J) ≅ₘ zeroTensor := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine equiv_of_equiv (fun j => finCongr (by simp)) fun x => ?_
  have h0 : (zeroTensor ⊕ₘ zeroTensor : MTensor k J).dims j₀ = 0 := by simp
  exact Fin.elim0 ((x j₀).cast h0)

theorem diagTensor_one_equiv_oneTensor (S : Finset J) :
    (diagTensor S 1 : MTensor k J) ≅ₘ oneTensor := by
  let e : ∀ j : J, Fin (if j ∈ S then 1 else 1) ≃ Fin (if j ∈ (Finset.univ : Finset J) then 1 else 1) :=
    fun j => finCongr (by by_cases h : j ∈ S <;> simp [h])
  refine equiv_of_equiv e fun x => ?_
  dsimp only [diagTensor, oneTensor, fullDiag]
  have h1 : ∃ v : Fin 1, ∀ j ∈ S, (x j).val = v.val := by
    refine ⟨⟨0, Nat.zero_lt_one⟩, fun j hj => ?_⟩
    have hlt : (x j).val < 1 := by simpa [hj] using (x j).isLt
    omega
  have h2 : ∃ v : Fin 1, ∀ j ∈ (Finset.univ : Finset J), (e j (x j)).val = v.val := by
    refine ⟨⟨0, Nat.zero_lt_one⟩, fun j _ => ?_⟩
    have hlt : (x j).val < 1 := by by_cases hj : j ∈ S <;> simpa [hj] using (x j).isLt
    simp only [e, finCongr_apply, Fin.val_cast]
    omega
  simp only [h1, h2, ↓reduceIte]

theorem oneTensor_kron (T : MTensor k J) :
    (oneTensor ⊠ₘ T : MTensor k J) ≅ₘ T := by
  let e : ∀ j : J, Fin ((oneTensor : MTensor k J).dims j * T.dims j) ≃ Fin (T.dims j) :=
    fun j => finCongr (by simp)
  refine equiv_of_equiv e fun x => ?_
  dsimp only [kron, oneTensor, fullDiag, diagTensor]
  have h1 : ∃ v : Fin 1, ∀ j ∈ (Finset.univ : Finset J),
      ((finProdFinEquiv.symm (x j)).1).val = v.val := by
    refine ⟨⟨0, Nat.zero_lt_one⟩, fun j _ => ?_⟩
    have hlt : ((finProdFinEquiv.symm (x j)).1).val < 1 := by
      simpa using ((finProdFinEquiv.symm (x j)).1).isLt
    omega
  simp only [h1, ↓reduceIte, one_mul]
  congr 1
  funext j
  ext
  have hlt : (x j).val < T.dims j := by simpa using (x j).isLt
  simp [e, Nat.mod_eq_of_lt hlt]

theorem kron_oneTensor (T : MTensor k J) :
    (T ⊠ₘ oneTensor : MTensor k J) ≅ₘ T := by
  let e : ∀ j : J, Fin (T.dims j * (oneTensor : MTensor k J).dims j) ≃ Fin (T.dims j) :=
    fun j => finCongr (by simp)
  refine equiv_of_equiv e fun x => ?_
  dsimp only [kron, oneTensor, fullDiag, diagTensor]
  have h1 : ∃ v : Fin 1, ∀ j ∈ (Finset.univ : Finset J),
      ((finProdFinEquiv.symm (x j)).2).val = v.val := by
    refine ⟨⟨0, Nat.zero_lt_one⟩, fun j _ => ?_⟩
    have hlt : ((finProdFinEquiv.symm (x j)).2).val < 1 := by
      simpa using ((finProdFinEquiv.symm (x j)).2).isLt
    omega
  simp only [h1, ↓reduceIte, mul_one]
  congr 1
  funext j
  ext
  simp [e]

theorem kron_comm (T S : MTensor k J) :
    (T ⊠ₘ S : MTensor k J) ≅ₘ (S ⊠ₘ T) := by
  let e : ∀ j : J, Fin (T.dims j * S.dims j) ≃ Fin (S.dims j * T.dims j) :=
    fun j => finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  refine equiv_of_equiv e fun x => ?_
  dsimp only [kron]
  rw [mul_comm]
  congr 1 <;> (congr 1; funext j; simp [e])

/-- Direct sum is monotone under restriction (when `J` is nonempty so the blocks are disjoint). -/
theorem directSum_mono [Nonempty J] {T₁ T₂ S₁ S₂ : MTensor k J}
    (hT : T₁ ≤ T₂) (hS : S₁ ≤ S₂) : T₁ ⊕ₘ S₁ ≤ T₂ ⊕ₘ S₂ := by
  rcases hT with ⟨A₁, hA₁⟩
  rcases hS with ⟨A₂, hA₂⟩
  let A : ∀ j : J, Matrix (Fin (T₁.dims j + S₁.dims j)) (Fin (T₂.dims j + S₂.dims j)) k :=
    fun j i' i =>
      blockEntry (A₁ j) (A₂ j) 0 (finSumFinEquiv.symm i') (finSumFinEquiv.symm i)
  refine ⟨A, ?_⟩
  refine ext_mk fun x' => ?_
  dsimp only [act, directSum]
  obtain ⟨j₀⟩ := ‹Nonempty J›
  by_cases hL' : ∀ j : J, (finSumFinEquiv.symm (x' j)).isLeft
  · rw [dite_eq_left_of_eq_true (eq_true hL')]
    have hsum :
        (∑ x : ∀ j : J, Fin (T₂.dims j + S₂.dims j),
          (∏ j : J, A j (x' j) (x j)) *
            (if hL : ∀ j : J, (finSumFinEquiv.symm (x j)).isLeft then
              T₂.entry fun j => (finSumFinEquiv.symm (x j)).getLeft (hL j)
            else if hR : ∀ j : J, (finSumFinEquiv.symm (x j)).isRight then
              S₂.entry fun j => (finSumFinEquiv.symm (x j)).getRight (hR j)
            else 0)) =
        ∑ y : ∀ j : J, Fin (T₂.dims j),
          (∏ j : J, A₁ j ((finSumFinEquiv.symm (x' j)).getLeft (hL' j)) (y j)) * T₂.entry y := by
      let emb : (∀ j : J, Fin (T₂.dims j)) → (∀ j : J, Fin (T₂.dims j + S₂.dims j)) :=
        fun y j => finSumFinEquiv (Sum.inl (y j))
      have hemb_inj : Function.Injective emb := by
        intro y₁ y₂ hy
        funext j
        have := congrFun hy j
        simpa [emb] using this
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun y₁ _ y₂ _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hLy : ∀ j : J, (finSumFinEquiv.symm (emb y j)).isLeft := by
          intro j; simp [emb]
        rw [dite_eq_left_of_eq_true (eq_true hLy)]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only [A, emb]
          rw [Equiv.symm_apply_apply]
          exact blockEntry_inl_left (A₁ j) (A₂ j) 0 (finSumFinEquiv.symm (x' j)) (hL' j) (y j)
        · congr 1; funext j; simp [emb]
      · intro x _ hxmem
        have hnotL : ¬ ∀ j : J, (finSumFinEquiv.symm (x j)).isLeft := by
          intro hLx
          apply hxmem
          refine Finset.mem_image.mpr
            ⟨fun j => (finSumFinEquiv.symm (x j)).getLeft (hLx j), Finset.mem_univ _, ?_⟩
          funext j
          exact finSumFinEquiv_inl_getLeft (x j) (hLx j)
        push Not at hnotL
        rcases hnotL with ⟨j, hj⟩
        have hAj0 : A j (x' j) (x j) = 0 :=
          blockEntry_left_not_left (A₁ j) (A₂ j) 0 (finSumFinEquiv.symm (x' j)) (hL' j)
            (finSumFinEquiv.symm (x j)) hj
        have hprod0 : (∏ i : J, A i (x' i) (x i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hAj0
        rw [hprod0, zero_mul]
    rw [hsum]
    exact entry_eq_of_eq_mk hA₁ (fun j => (finSumFinEquiv.symm (x' j)).getLeft (hL' j))
  · rw [dite_eq_right_of_eq_false (eq_false hL')]
    by_cases hR' : ∀ j : J, (finSumFinEquiv.symm (x' j)).isRight
    · rw [dite_eq_left_of_eq_true (eq_true hR')]
      have hsum :
          (∑ x : ∀ j : J, Fin (T₂.dims j + S₂.dims j),
            (∏ j : J, A j (x' j) (x j)) *
              (if hL : ∀ j : J, (finSumFinEquiv.symm (x j)).isLeft then
                T₂.entry fun j => (finSumFinEquiv.symm (x j)).getLeft (hL j)
              else if hR : ∀ j : J, (finSumFinEquiv.symm (x j)).isRight then
                S₂.entry fun j => (finSumFinEquiv.symm (x j)).getRight (hR j)
              else 0)) =
          ∑ y : ∀ j : J, Fin (S₂.dims j),
            (∏ j : J, A₂ j ((finSumFinEquiv.symm (x' j)).getRight (hR' j)) (y j)) * S₂.entry y := by
        let emb : (∀ j : J, Fin (S₂.dims j)) → (∀ j : J, Fin (T₂.dims j + S₂.dims j)) :=
          fun y j => finSumFinEquiv (Sum.inr (y j))
        have hemb_inj : Function.Injective emb := by
          intro y₁ y₂ hy
          funext j
          have := congrFun hy j
          simpa [emb] using this
        rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun y₁ _ y₂ _ h => hemb_inj h)]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hLy : ¬ ∀ j : J, (finSumFinEquiv.symm (emb y j)).isLeft := by
            intro h; have := h j₀; simp [emb] at this
          have hRy : ∀ j : J, (finSumFinEquiv.symm (emb y j)).isRight := by
            intro j; simp [emb]
          rw [dite_eq_right_of_eq_false (eq_false hLy), dite_eq_left_of_eq_true (eq_true hRy)]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            dsimp only [A, emb]
            rw [Equiv.symm_apply_apply]
            exact blockEntry_inr_right (A₁ j) (A₂ j) 0 (finSumFinEquiv.symm (x' j)) (hR' j) (y j)
          · congr 1; funext j; simp [emb]
        · intro x _ hxmem
          have hnotR : ¬ ∀ j : J, (finSumFinEquiv.symm (x j)).isRight := by
            intro hRx
            apply hxmem
            refine Finset.mem_image.mpr
              ⟨fun j => (finSumFinEquiv.symm (x j)).getRight (hRx j), Finset.mem_univ _, ?_⟩
            funext j
            exact finSumFinEquiv_inr_getRight (x j) (hRx j)
          push Not at hnotR
          rcases hnotR with ⟨j, hj⟩
          have hAj0 : A j (x' j) (x j) = 0 :=
            blockEntry_right_not_right (A₁ j) (A₂ j) 0 (finSumFinEquiv.symm (x' j)) (hR' j)
              (finSumFinEquiv.symm (x j)) hj
          have hprod0 : (∏ i : J, A i (x' i) (x i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) hAj0
          rw [hprod0, zero_mul]
      rw [hsum]
      exact entry_eq_of_eq_mk hA₂ (fun j => (finSumFinEquiv.symm (x' j)).getRight (hR' j))
    · rw [dite_eq_right_of_eq_false (eq_false hR')]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hLx : ∀ j : J, (finSumFinEquiv.symm (x j)).isLeft
      · push Not at hL'
        rcases hL' with ⟨j, hj⟩
        have hAj0 : A j (x' j) (x j) = 0 := by
          dsimp only [A]
          cases h1 : finSumFinEquiv.symm (x' j) with
          | inl a' => simp [h1] at hj
          | inr b' =>
            cases h2 : finSumFinEquiv.symm (x j) with
            | inl a => rfl
            | inr b => have := hLx j; simp [h2] at this
        have hprod0 : (∏ i : J, A i (x' i) (x i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hAj0
        rw [hprod0, zero_mul]
      · by_cases hRx : ∀ j : J, (finSumFinEquiv.symm (x j)).isRight
        · push Not at hR'
          rcases hR' with ⟨j, hj⟩
          have hAj0 : A j (x' j) (x j) = 0 := by
            dsimp only [A]
            cases h1 : finSumFinEquiv.symm (x' j) with
            | inl a' =>
              cases h2 : finSumFinEquiv.symm (x j) with
              | inl a => have := hRx j; simp [h2] at this
              | inr b => rfl
            | inr b' => simp [h1] at hj
          have hprod0 : (∏ i : J, A i (x' i) (x i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) hAj0
          rw [hprod0, zero_mul]
        · rw [dite_eq_right_of_eq_false (eq_false hLx),
            dite_eq_right_of_eq_false (eq_false hRx), mul_zero]

/-- Kronecker product is monotone under restriction. -/
theorem kron_mono {T₁ T₂ S₁ S₂ : MTensor k J}
    (hT : T₁ ≤ T₂) (hS : S₁ ≤ S₂) : T₁ ⊠ₘ S₁ ≤ T₂ ⊠ₘ S₂ := by
  rcases hT with ⟨A₁, hA₁⟩
  rcases hS with ⟨A₂, hA₂⟩
  let A : ∀ j : J, Matrix (Fin (T₁.dims j * S₁.dims j)) (Fin (T₂.dims j * S₂.dims j)) k :=
    fun j i' i =>
      A₁ j (finProdFinEquiv.symm i').1 (finProdFinEquiv.symm i).1 *
      A₂ j (finProdFinEquiv.symm i').2 (finProdFinEquiv.symm i).2
  refine ⟨A, ?_⟩
  refine ext_mk fun x' => ?_
  dsimp only [act, kron]
  let e : (∀ j : J, Fin (T₂.dims j * S₂.dims j)) ≃
      (∀ j : J, Fin (T₂.dims j)) × (∀ j : J, Fin (S₂.dims j)) :=
    { toFun := fun x =>
        (fun j => (finProdFinEquiv.symm (x j)).1, fun j => (finProdFinEquiv.symm (x j)).2)
      invFun := fun p j => finProdFinEquiv (p.1 j, p.2 j)
      left_inv := fun x => by funext j; exact finProdFinEquiv.apply_symm_apply (x j)
      right_inv := fun p => by ext j <;> simp }
  rw [Fintype.sum_equiv e _
    (fun p =>
      ((∏ j : J, A₁ j (finProdFinEquiv.symm (x' j)).1 (p.1 j)) * T₂.entry p.1) *
      ((∏ j : J, A₂ j (finProdFinEquiv.symm (x' j)).2 (p.2 j)) * S₂.entry p.2))]
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have h1 := entry_eq_of_eq_mk hA₁ (fun j => (finProdFinEquiv.symm (x' j)).1)
    have h2 := entry_eq_of_eq_mk hA₂ (fun j => (finProdFinEquiv.symm (x' j)).2)
    dsimp only [act] at h1 h2
    rw [h1, h2]
  · intro x
    simp only [A, e, Equiv.coe_fn_mk]
    rw [Finset.prod_mul_distrib]
    ring

theorem tpow_mono {T₁ T₂ : MTensor k J} (h : T₁ ≤ T₂) (n : ℕ) :
    T₁.tpow n ≤ T₂.tpow n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact kron_mono ih h

/-! ### Diagonal Tensors, Wires, and Wire Contraction -/

/-- Increasing the shared-label dimension of a nonempty diagonal tensor is a restriction. -/
theorem diagTensor_mono_dim {S : Finset J} (hS : S.Nonempty)
    {p q : ℕ} (h : p ≤ q) :
    (diagTensor S p : MTensor k J) ≤ diagTensor S q := by
  let f : ∀ j : J, Fin (if j ∈ S then p else 1) → Fin (if j ∈ S then q else 1) :=
    fun j i =>
      if hj : j ∈ S then
        ((i.cast (by simp [hj])).castLE h).cast (by simp [hj])
      else
        i.cast (by simp [hj])
  refine restrict_of_fun f fun x => ?_
  dsimp only [diagTensor]
  have hval : ∀ j (hj : j ∈ S), (f j (x j)).val = (x j).val := fun j hj => by
    simp [f, hj]
  have hiff :
      (∃ v : Fin p, ∀ j ∈ S, (x j).val = v.val) ↔
      (∃ v : Fin q, ∀ j ∈ S, (f j (x j)).val = v.val) := by
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v.castLE h, fun j hj => by rw [hval j hj, hv j hj]; rfl⟩
    · rintro ⟨v, hv⟩
      rcases hS with ⟨j₀, hj₀⟩
      have hlt : v.val < p := by
        have h0 := hv j₀ hj₀
        rw [hval j₀ hj₀] at h0
        have hxj : (x j₀).val < p := by simpa [hj₀] using (x j₀).isLt
        omega
      exact ⟨⟨v.val, hlt⟩, fun j hj => by rw [← hval j hj, hv j hj]⟩
  by_cases hp : ∃ v : Fin p, ∀ j ∈ S, (x j).val = v.val
  · simp only [hp, hiff.mp hp, ↓reduceIte]
  · simp only [hp, show ¬ ∃ v : Fin q, ∀ j ∈ S, (f j (x j)).val = v.val from
      fun hq => hp (hiff.mpr hq), ↓reduceIte]

/-- A singleton diagonal of positive dimension is equivalent to the unit tensor `1`. -/
theorem diagTensor_singleton_equiv_one (a : J) {q : ℕ} (hq : 0 < q) :
    (diagTensor ({a} : Finset J) q : MTensor k J) ≅ₘ oneTensor := by
  constructor
  · refine restrict_of_fun (fun j _ => ⟨0, by simp⟩) fun x => ?_
    dsimp only [diagTensor, oneTensor, fullDiag]
    have h1 : ∃ v : Fin q, ∀ j ∈ ({a} : Finset J), (x j).val = v.val :=
      ⟨(x a).cast (by simp), fun j hj => by
        rw [Finset.mem_singleton.mp hj]; rfl⟩
    have h2 : ∃ v : Fin 1, ∀ j ∈ (Finset.univ : Finset J), (0 : ℕ) = v.val :=
      ⟨⟨0, Nat.zero_lt_one⟩, fun _ _ => rfl⟩
    simp only [h1, h2, ↓reduceIte]
  · refine restrict_of_fun
      (fun j _ => ⟨0, by by_cases hj : j ∈ ({a} : Finset J) <;> simp [hj, hq]⟩) fun x => ?_
    dsimp only [diagTensor, oneTensor, fullDiag]
    have h1 : ∃ v : Fin 1, ∀ j ∈ (Finset.univ : Finset J), (x j).val = v.val := by
      refine ⟨⟨0, Nat.zero_lt_one⟩, fun j _ => ?_⟩
      have hlt : (x j).val < 1 := by simpa using (x j).isLt
      omega
    have h2 : ∃ v : Fin q, ∀ j ∈ ({a} : Finset J), (0 : ℕ) = v.val :=
      ⟨⟨0, hq⟩, fun _ _ => rfl⟩
    simp only [h1, h2, ↓reduceIte]

theorem wire_self_equiv_one (a : J) {q : ℕ} (hq : 0 < q) :
    (wire a a q : MTensor k J) ≅ₘ oneTensor := by
  have hpair : ({a, a} : Finset J) = {a} := Finset.pair_eq_singleton a
  simpa only [wire, hpair] using diagTensor_singleton_equiv_one (k := k) a hq

theorem oneTensor_le_diagTensor (S : Finset J) {q : ℕ} (hq : 0 < q) :
    (oneTensor : MTensor k J) ≤ diagTensor S q := by
  refine restrict_of_fun
    (fun j _ => ⟨0, by by_cases hj : j ∈ S <;> simp [hj, hq]⟩) fun x => ?_
  dsimp only [diagTensor, oneTensor, fullDiag]
  have h1 : ∃ v : Fin 1, ∀ j ∈ (Finset.univ : Finset J), (x j).val = v.val := by
    refine ⟨⟨0, Nat.zero_lt_one⟩, fun j _ => ?_⟩
    have hlt : (x j).val < 1 := by simpa using (x j).isLt
    omega
  have h2 : ∃ v : Fin q, ∀ j ∈ S, (0 : ℕ) = v.val :=
    ⟨⟨0, hq⟩, fun _ _ => rfl⟩
  simp only [h1, h2, ↓reduceIte]

/-- Over a field, every nonzero tensor restricts to the unit tensor `1`. -/
theorem oneTensor_le_of_isNonzero {k : Type*} [Field k] [Nonempty J]
    {T : MTensor k J} (hT : T.IsNonzero) :
    (oneTensor : MTensor k J) ≤ T := by
  rcases hT with ⟨x₀, hx₀⟩
  let j₀ : J := Classical.arbitrary J
  let A : ∀ j : J, Matrix (Fin ((oneTensor (k := k) (J := J)).dims j)) (Fin (T.dims j)) k :=
    fun j _ i => if i = x₀ j then (if j = j₀ then (T.entry x₀)⁻¹ else 1) else 0
  refine ⟨A, ?_⟩
  refine ext_mk fun x' => ?_
  rw [Fintype.sum_eq_single x₀]
  · have hprod : (∏ j : J, A j (x' j) (x₀ j)) = (T.entry x₀)⁻¹ := by
      simp only [A, ↓reduceIte]
      rw [Finset.prod_ite_eq' Finset.univ j₀]
      simp
    have h1 : ∃ v : Fin 1, ∀ j ∈ (Finset.univ : Finset J), (x' j).val = v.val := by
      refine ⟨⟨0, Nat.zero_lt_one⟩, fun j _ => ?_⟩
      have hlt : (x' j).val < 1 := by simpa using (x' j).isLt
      omega
    rw [hprod, inv_mul_cancel₀ hx₀]
    simp only [h1, ↓reduceIte]
  · intro x hx
    have hex : ∃ j : J, x j ≠ x₀ j := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rcases hex with ⟨j, hj⟩
    have h0 : (∏ i : J, A i (x' i) (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [A, hj])
    rw [h0, zero_mul]

/-- Tensoring two shared-label diagonals on the same subset `S` multiplies their dimensions:
`Δ_S(p) ⊠ₘ Δ_S(q) ≅ₘ Δ_S(p * q)`. -/
theorem diagTensor_kron (S : Finset J) (p q : ℕ) :
    (diagTensor S p ⊠ₘ diagTensor S q : MTensor k J) ≅ₘ diagTensor S (p * q) := by
  let e : ∀ j : J,
      Fin ((if j ∈ S then p else 1) * (if j ∈ S then q else 1)) ≃
      Fin (if j ∈ S then p * q else 1) :=
    fun j => finCongr (by by_cases hj : j ∈ S <;> simp [hj])
  refine equiv_of_equiv e fun x => ?_
  dsimp only [kron, diagTensor]
  have hiff :
      ((∃ v₁ : Fin p, ∀ j ∈ S, ((finProdFinEquiv.symm (x j)).1).val = v₁.val) ∧
       (∃ v₂ : Fin q, ∀ j ∈ S, ((finProdFinEquiv.symm (x j)).2).val = v₂.val)) ↔
      (∃ v : Fin (p * q), ∀ j ∈ S, (e j (x j)).val = v.val) := by
    constructor
    · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
      have hlt : v₁.val * q + v₂.val < p * q := by
        have h1 : (v₁.val + 1) * q ≤ p * q := Nat.mul_le_mul_right q v₁.isLt
        have h2 : v₂.val < q := v₂.isLt
        linarith
      refine ⟨⟨v₁.val * q + v₂.val, hlt⟩, fun j hj => ?_⟩
      have hdiv : (x j).val / q = v₁.val := by simpa [hj] using hv₁ j hj
      have hmod : (x j).val % q = v₂.val := by simpa [hj] using hv₂ j hj
      have hdm : q * ((x j).val / q) + (x j).val % q = (x j).val := Nat.div_add_mod (x j).val q
      simp only [e, finCongr_apply, Fin.val_cast]
      rw [hdiv, hmod, mul_comm] at hdm
      omega
    · rintro ⟨v, hv⟩
      have hq_pos : 0 < q := Nat.pos_of_mul_pos_left v.pos
      have hv1 : v.val / q < p :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (mul_comm p q))
      have hv2 : v.val % q < q := Nat.mod_lt _ hq_pos
      refine ⟨⟨⟨v.val / q, hv1⟩, fun j hj => ?_⟩, ⟨⟨v.val % q, hv2⟩, fun j hj => ?_⟩⟩
      · have hxj : (x j).val = v.val := by simpa [e] using hv j hj
        simp [hj, hxj]
      · have hxj : (x j).val = v.val := by simpa [e] using hv j hj
        simp [hj, hxj]
  by_cases h1 : ∃ v₁ : Fin p, ∀ j ∈ S, ((finProdFinEquiv.symm (x j)).1).val = v₁.val
  · by_cases h2 : ∃ v₂ : Fin q, ∀ j ∈ S, ((finProdFinEquiv.symm (x j)).2).val = v₂.val
    · simp only [h1, h2, hiff.mp ⟨h1, h2⟩, ↓reduceIte, mul_one]
    · simp only [h1, h2, show ¬ ∃ v : Fin (p * q), ∀ j ∈ S, (e j (x j)).val = v.val from
        fun hv => h2 (hiff.mpr hv).2, ↓reduceIte, mul_zero]
  · simp only [h1, show ¬ ∃ v : Fin (p * q), ∀ j ∈ S, (e j (x j)).val = v.val from
      fun hv => h1 (hiff.mpr hv).1, ↓reduceIte, zero_mul]

/-- Kronecker power of a shared-label diagonal: `Δ_S(q)^{⊠ₘ n} ≅ₘ Δ_S(q^n)`. -/
theorem diagTensor_tpow (S : Finset J) (q n : ℕ) :
    ((diagTensor S q : MTensor k J).tpow n) ≅ₘ diagTensor S (q ^ n) := by
  induction n with
  | zero =>
    simpa [tpow] using (diagTensor_one_equiv_oneTensor (k := k) S).symm
  | succ n ih =>
    calc (diagTensor S q : MTensor k J).tpow (n + 1)
        = (diagTensor S q).tpow n ⊠ₘ diagTensor S q := rfl
      _ ≅ₘ diagTensor S (q ^ n) ⊠ₘ diagTensor S q :=
          ⟨kron_mono ih.1 le_rfl, kron_mono ih.2 le_rfl⟩
      _ ≅ₘ diagTensor S (q ^ n * q) := diagTensor_kron S (q ^ n) q
      _ = diagTensor S (q ^ (n + 1)) := by rw [pow_succ]

/-- Direct sum of full diagonals adds dimensions: `Δ_J(r) ⊕ₘ Δ_J(s) ≅ₘ Δ_J(r + s)`. -/
theorem fullDiag_add [Nonempty J] (r s : ℕ) :
    (fullDiag r ⊕ₘ fullDiag s : MTensor k J) ≅ₘ fullDiag (r + s) := by
  let e : ∀ j : J, Fin ((if j ∈ (Finset.univ : Finset J) then r else 1) +
      (if j ∈ (Finset.univ : Finset J) then s else 1)) ≃
      Fin (if j ∈ (Finset.univ : Finset J) then r + s else 1) :=
    fun j => finCongr (by simp)
  refine equiv_of_equiv e fun x => ?_
  dsimp only [directSum, fullDiag, diagTensor]
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hval_e : ∀ j, (e j (x j)).val = (x j).val := fun j => by simp [e]
  by_cases hL : ∀ j : J, (finSumFinEquiv.symm (x j)).isLeft
  · rw [dite_eq_left_of_eq_true (eq_true hL)]
    have hgetL : ∀ j, ((finSumFinEquiv.symm (x j)).getLeft (hL j)).val = (x j).val :=
      fun j => finSumFinEquiv_getLeft_val (x j) (hL j)
    have hlt : ∀ j, (x j).val < r := by
      intro j
      rw [← hgetL j]
      simpa using ((finSumFinEquiv.symm (x j)).getLeft (hL j)).isLt
    have hiff :
        (∃ v : Fin r, ∀ j ∈ (Finset.univ : Finset J),
          ((finSumFinEquiv.symm (x j)).getLeft (hL j)).val = v.val) ↔
        (∃ v : Fin (r + s), ∀ j ∈ (Finset.univ : Finset J), (e j (x j)).val = v.val) := by
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨v.castAdd s, fun j hj => by rw [hval_e, ← hgetL, hv j hj]; rfl⟩
      · rintro ⟨v, hv⟩
        have hvlt : v.val < r := by
          have := hv j₀ (Finset.mem_univ j₀); rw [hval_e] at this; have := hlt j₀; omega
        exact ⟨⟨v.val, hvlt⟩, fun j hj => by rw [hgetL, ← hval_e, hv j hj]⟩
    by_cases hp : ∃ v : Fin r, ∀ j ∈ (Finset.univ : Finset J),
        ((finSumFinEquiv.symm (x j)).getLeft (hL j)).val = v.val
    · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun hc => hp (hiff.mpr hc))]
  · rw [dite_eq_right_of_eq_false (eq_false hL)]
    by_cases hR : ∀ j : J, (finSumFinEquiv.symm (x j)).isRight
    · rw [dite_eq_left_of_eq_true (eq_true hR)]
      have hgetR : ∀ j, r + ((finSumFinEquiv.symm (x j)).getRight (hR j)).val = (x j).val := by
        intro j
        have := finSumFinEquiv_getRight_val (x j) (hR j)
        simpa using this
      have hiff :
          (∃ v : Fin s, ∀ j ∈ (Finset.univ : Finset J),
            ((finSumFinEquiv.symm (x j)).getRight (hR j)).val = v.val) ↔
          (∃ v : Fin (r + s), ∀ j ∈ (Finset.univ : Finset J), (e j (x j)).val = v.val) := by
        constructor
        · rintro ⟨v, hv⟩
          exact ⟨v.natAdd r, fun j hj => by
            rw [hval_e, ← hgetR j, hv j hj]; simp [Fin.natAdd]⟩
        · rintro ⟨v, hv⟩
          have hvge : r ≤ v.val := by
            have := hv j₀ (Finset.mem_univ j₀); rw [hval_e, ← hgetR j₀] at this; omega
          have hvlt : v.val - r < s := by have := v.isLt; omega
          exact ⟨⟨v.val - r, hvlt⟩, fun j hj => by
            have h0 := hv j hj; rw [hval_e, ← hgetR j] at h0
            change ((finSumFinEquiv.symm (x j)).getRight (hR j)).val = v.val - r
            omega⟩
      by_cases hp : ∃ v : Fin s, ∀ j ∈ (Finset.univ : Finset J),
          ((finSumFinEquiv.symm (x j)).getRight (hR j)).val = v.val
      · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (fun hc => hp (hiff.mpr hc))]
    · rw [dite_eq_right_of_eq_false (eq_false hR)]
      have hneg : ¬ ∃ v : Fin (r + s), ∀ j ∈ (Finset.univ : Finset J), (e j (x j)).val = v.val := by
        rintro ⟨v, hv⟩
        push Not at hL hR
        rcases hL with ⟨j₁, hj₁⟩
        rcases hR with ⟨j₂, hj₂⟩
        have hj₁R : (finSumFinEquiv.symm (x j₁)).isRight := by
          cases h : finSumFinEquiv.symm (x j₁) <;> simp_all
        have hj₂L : (finSumFinEquiv.symm (x j₂)).isLeft := by
          cases h : finSumFinEquiv.symm (x j₂) <;> simp_all
        have h1ge : r ≤ (x j₁).val := by
          have := finSumFinEquiv_getRight_val (x j₁) hj₁R
          have : r + ((finSumFinEquiv.symm (x j₁)).getRight hj₁R).val = (x j₁).val := by
            simpa using this
          omega
        have h2lt : (x j₂).val < r := by
          rw [← finSumFinEquiv_getLeft_val (x j₂) hj₂L]
          simpa using ((finSumFinEquiv.symm (x j₂)).getLeft hj₂L).isLt
        have hv1 := hv j₁ (Finset.mem_univ j₁)
        have hv2 := hv j₂ (Finset.mem_univ j₂)
        rw [hval_e] at hv1 hv2
        omega
      simp only [hneg, ↓reduceIte]

/-- Monotonicity of shared-label diagonals under subset inclusion: for nonempty `S ⊆ T`,
`Δ_S(q) ≤ Δ_T(q)` (by summing out all coordinates in `T \ S`). -/
theorem diagTensor_mono_set {S T : Finset J}
    (hS : S.Nonempty) (hST : S ⊆ T) (q : ℕ) :
    (diagTensor S q : MTensor k J) ≤ diagTensor T q := by
  let A : ∀ j : J,
      Matrix (Fin ((diagTensor (k := k) S q).dims j))
             (Fin ((diagTensor (k := k) T q).dims j)) k :=
    fun j i' i =>
      if j ∈ S then (if i'.val = i.val then 1 else 0) else 1
  refine ⟨A, ?_⟩
  refine ext_mk fun x' => ?_
  dsimp only [act, diagTensor]
  rcases hS with ⟨j₀, hj₀⟩
  by_cases hmatch : ∃ v : Fin q, ∀ j ∈ S, (x' j).val = v.val
  · rcases hmatch with ⟨v, hv⟩
    have hmatch' : ∃ v : Fin q, ∀ j ∈ S, (x' j).val = v.val := ⟨v, hv⟩
    simp only [hmatch', ↓reduceIte]
    let x₀ : ∀ j : J, Fin (if j ∈ T then q else 1) :=
      fun j => if hj : j ∈ T then v.cast (by simp [hj]) else ⟨0, by simp [hj]⟩
    rw [Fintype.sum_eq_single x₀]
    · have hprod : (∏ j : J, A j (x' j) (x₀ j)) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        dsimp only [A, x₀]
        by_cases hjS : j ∈ S
        · have hjT : j ∈ T := hST hjS
          simp [hjS, hjT, hv j hjS]
        · simp [hjS]
      have hx0 : ∃ w : Fin q, ∀ j ∈ T, (x₀ j).val = w.val :=
        ⟨v, fun j hj => by simp [x₀, hj]⟩
      rw [hprod]
      simp only [hx0, ↓reduceIte, mul_one]
    · intro x hx
      by_cases hxT : ∃ w : Fin q, ∀ j ∈ T, (x j).val = w.val
      · rcases hxT with ⟨w, hw⟩
        by_cases hwv : w.val = v.val
        · exfalso; apply hx; funext j; ext
          by_cases hjT : j ∈ T
          · simp [x₀, hjT, hw j hjT, hwv]
          · have hlt : (x j).val < 1 := by simpa [hjT] using (x j).isLt
            simp [x₀, hjT]; omega
        · have hAj0 : A j₀ (x' j₀) (x j₀) = 0 := by
            have h1 := hv j₀ hj₀
            have h2 := hw j₀ (hST hj₀)
            simp [A, hj₀, h1, h2, Ne.symm hwv]
          have hprod0 : (∏ j : J, A j (x' j) (x j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) hAj0
          rw [hprod0, zero_mul]
      · simp only [hxT, ↓reduceIte, mul_zero]
  · simp only [hmatch, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxT : ∃ w : Fin q, ∀ j ∈ T, (x j).val = w.val
    · rcases hxT with ⟨w, hw⟩
      have hex : ∃ j ∈ S, (x' j).val ≠ (x j).val := by
        by_contra hall
        push Not at hall
        exact hmatch ⟨w, fun j hj => by rw [hall j hj, hw j (hST hj)]⟩
      rcases hex with ⟨j, hjS, hne⟩
      have hprod0 : (∏ i : J, A i (x' i) (x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [A, hjS, hne])
      rw [hprod0, zero_mul]
    · simp only [hxT, ↓reduceIte, mul_zero]

/-- Any two sites in `S` support a wire restricted from `Δ_S(q)`. -/
theorem wire_le_diagTensor {S : Finset J} {a b : J}
    (ha : a ∈ S) (hb : b ∈ S) (q : ℕ) :
    (wire a b q : MTensor k J) ≤ diagTensor S q :=
  diagTensor_mono_set ⟨a, by simp⟩
    (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩) q

/-- Wire contraction (the algebraic source of the triangle inequality):
`E_{ac}(q) ≤ E_{ab}(q) ⊠ₘ E_{bc}(q)`. -/
theorem wire_le_wire_kron_wire (a b c : J) (q : ℕ) :
    (wire a c q : MTensor k J) ≤ wire a b q ⊠ₘ wire b c q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact le_of_dim_zero _ _ (j₀ := a) (by simp)
  · by_cases hab : a = b
    · subst hab
      exact (oneTensor_kron (wire a c q)).2.trans
        (kron_mono (wire_self_equiv_one a hq).2 le_rfl)
    · by_cases hbc : b = c
      · subst hbc
        exact (kron_oneTensor (wire a b q)).2.trans
          (kron_mono le_rfl (wire_self_equiv_one b hq).2)
      · by_cases hac : a = c
        · subst hac
          exact (wire_self_equiv_one a hq).1.trans
            ((oneTensor_kron oneTensor).2.trans
              (kron_mono (oneTensor_le_diagTensor _ hq) (oneTensor_le_diagTensor _ hq)))
        · -- Distinct sites `a, b, c`: explicit contraction at `b`.
          let A : ∀ j : J,
              Matrix (Fin ((wire (k := k) a c q).dims j))
                     (Fin ((wire (k := k) a b q ⊠ₘ wire b c q).dims j)) k :=
            fun j i' i =>
              if j = a then
                if (finProdFinEquiv.symm i).1.val = i'.val then 1 else 0
              else if j = c then
                if (finProdFinEquiv.symm i).2.val = i'.val then 1 else 0
              else if j = b then
                if (finProdFinEquiv.symm i).1.val = (finProdFinEquiv.symm i).2.val then 1 else 0
              else 1
          refine ⟨A, ?_⟩
          refine ext_mk fun x' => ?_
          dsimp only [act, kron, wire, diagTensor]
          have hxa_lt : (x' a).val < q := by simpa using (x' a).isLt
          by_cases hEq : (x' a).val = (x' c).val
          · have hmatch : ∃ v : Fin q, ∀ j ∈ ({a, c} : Finset J), (x' j).val = v.val := by
              refine ⟨⟨(x' a).val, hxa_lt⟩, fun j hj => ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · rfl
              · rw [Finset.mem_singleton.mp hj']; exact hEq.symm
            simp only [hmatch, ↓reduceIte]
            let v : Fin q := ⟨(x' a).val, hxa_lt⟩
            let x₀ : ∀ j : J, Fin ((if j ∈ ({a, b} : Finset J) then q else 1) *
                (if j ∈ ({b, c} : Finset J) then q else 1)) :=
              fun j =>
                finProdFinEquiv
                  (if hj₁ : j ∈ ({a, b} : Finset J) then v.cast (by simp [hj₁]) else ⟨0, by simp [hj₁]⟩,
                   if hj₂ : j ∈ ({b, c} : Finset J) then v.cast (by simp [hj₂]) else ⟨0, by simp [hj₂]⟩)
            rw [Fintype.sum_eq_single x₀]
            · have hprod : (∏ j : J, A j (x' j) (x₀ j)) = 1 := by
                refine Finset.prod_eq_one fun j _ => ?_
                dsimp only [A, x₀]
                by_cases hja : j = a
                · subst hja; simp [v]
                · by_cases hjc : j = c
                  · subst hjc; simp [hja, v, hEq]
                  · by_cases hjb : j = b
                    · subst hjb; simp [hja, hjc, v]
                    · simp [hja, hjc, hjb]
              have h1 : ∃ w : Fin q, ∀ j ∈ ({a, b} : Finset J),
                  ((finProdFinEquiv.symm (x₀ j)).1).val = w.val := by
                refine ⟨v, fun j hj => ?_⟩
                dsimp only [x₀]
                rw [Equiv.symm_apply_apply, dite_eq_left_of_eq_true (eq_true hj)]
                rfl
              have h2 : ∃ w : Fin q, ∀ j ∈ ({b, c} : Finset J),
                  ((finProdFinEquiv.symm (x₀ j)).2).val = w.val := by
                refine ⟨v, fun j hj => ?_⟩
                dsimp only [x₀]
                rw [Equiv.symm_apply_apply, dite_eq_left_of_eq_true (eq_true hj)]
                rfl
              rw [hprod]
              simp only [h1, h2, ↓reduceIte, mul_one]
            · intro x hx
              by_cases h1 : ∃ w₁ : Fin q, ∀ j ∈ ({a, b} : Finset J),
                  ((finProdFinEquiv.symm (x j)).1).val = w₁.val
              · by_cases h2 : ∃ w₂ : Fin q, ∀ j ∈ ({b, c} : Finset J),
                    ((finProdFinEquiv.symm (x j)).2).val = w₂.val
                · rcases h1 with ⟨w₁, hw₁⟩
                  rcases h2 with ⟨w₂, hw₂⟩
                  by_cases hwa : w₁.val = (x' a).val
                  · by_cases hwb : w₁.val = w₂.val
                    · exfalso; apply hx; funext j
                      apply finProdFinEquiv.symm.injective
                      dsimp only [x₀]
                      rw [Equiv.symm_apply_apply]
                      ext
                      · by_cases hj₁ : j ∈ ({a, b} : Finset J)
                        · rw [dite_eq_left_of_eq_true (eq_true hj₁), hw₁ j hj₁, hwa]
                          rfl
                        · rw [dite_eq_right_of_eq_false (eq_false hj₁)]
                          have hlt : ((finProdFinEquiv.symm (x j)).1).val < 1 := by
                            simpa [hj₁] using ((finProdFinEquiv.symm (x j)).1).isLt
                          change ((finProdFinEquiv.symm (x j)).1).val = 0
                          omega
                      · by_cases hj₂ : j ∈ ({b, c} : Finset J)
                        · rw [dite_eq_left_of_eq_true (eq_true hj₂), hw₂ j hj₂, ← hwb, hwa]
                          rfl
                        · rw [dite_eq_right_of_eq_false (eq_false hj₂)]
                          have hlt : ((finProdFinEquiv.symm (x j)).2).val < 1 := by
                            simpa [hj₂] using ((finProdFinEquiv.symm (x j)).2).isLt
                          change ((finProdFinEquiv.symm (x j)).2).val = 0
                          omega
                    · have hAb : A b (x' b) (x b) = 0 := by
                        have hb1 := hw₁ b (by simp)
                        have hb2 := hw₂ b (by simp)
                        simp only [A, Ne.symm hab, hbc, hb1, hb2, hwb, ↓reduceIte]
                      have hprod0 : (∏ j : J, A j (x' j) (x j)) = 0 :=
                        Finset.prod_eq_zero (Finset.mem_univ b) hAb
                      rw [hprod0, zero_mul]
                  · have hAa : A a (x' a) (x a) = 0 := by
                      have ha1 := hw₁ a (by simp)
                      simp only [A, ha1, hwa, ↓reduceIte]
                    have hprod0 : (∏ j : J, A j (x' j) (x j)) = 0 :=
                      Finset.prod_eq_zero (Finset.mem_univ a) hAa
                    rw [hprod0, zero_mul]
                · simp only [h2, ↓reduceIte, mul_zero]
              · simp only [h1, ↓reduceIte, zero_mul, mul_zero]
          · have hno : ¬ ∃ v : Fin q, ∀ j ∈ ({a, c} : Finset J), (x' j).val = v.val := by
              rintro ⟨v, hv⟩
              have ha' := hv a (by simp)
              have hc' := hv c (by simp)
              exact hEq (ha'.trans hc'.symm)
            simp only [hno, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases h1 : ∃ w₁ : Fin q, ∀ j ∈ ({a, b} : Finset J),
                ((finProdFinEquiv.symm (x j)).1).val = w₁.val
            · by_cases h2 : ∃ w₂ : Fin q, ∀ j ∈ ({b, c} : Finset J),
                  ((finProdFinEquiv.symm (x j)).2).val = w₂.val
              · rcases h1 with ⟨w₁, hw₁⟩
                rcases h2 with ⟨w₂, hw₂⟩
                by_cases hwa : w₁.val = (x' a).val
                · by_cases hwb : w₁.val = w₂.val
                  · have hwc : w₂.val ≠ (x' c).val := by omega
                    have hAc : A c (x' c) (x c) = 0 := by
                      have hc2 := hw₂ c (by simp)
                      simp only [A, Ne.symm hac, hc2, hwc, ↓reduceIte]
                    have hprod0 : (∏ j : J, A j (x' j) (x j)) = 0 :=
                      Finset.prod_eq_zero (Finset.mem_univ c) hAc
                    rw [hprod0, zero_mul]
                  · have hAb : A b (x' b) (x b) = 0 := by
                      have hb1 := hw₁ b (by simp)
                      have hb2 := hw₂ b (by simp)
                      simp only [A, Ne.symm hab, hbc, hb1, hb2, hwb, ↓reduceIte]
                    have hprod0 : (∏ j : J, A j (x' j) (x j)) = 0 :=
                      Finset.prod_eq_zero (Finset.mem_univ b) hAb
                    rw [hprod0, zero_mul]
                · have hAa : A a (x' a) (x a) = 0 := by
                    have ha1 := hw₁ a (by simp)
                    simp only [A, ha1, hwa, ↓reduceIte]
                  have hprod0 : (∏ j : J, A j (x' j) (x j)) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ a) hAa
                  rw [hprod0, zero_mul]
              · simp only [h2, ↓reduceIte, mul_zero]
            · simp only [h1, ↓reduceIte, zero_mul, mul_zero]

/-! ### Placement of an `r`-Legged Tensor onto Sites in `J` -/

/-- Place an `r`-legged tensor `T : MTensor k (Fin r)` at sites `x : Fin r → J` by grouping
all legs mapped to the same site `j` into a single local space of dimension
`∏_{i : x i = j} T.dims i`, and placing a 1-dimensional space at unused sites. -/
@[reducible]
noncomputable def place {r : ℕ} (T : MTensor k (Fin r)) (x : Fin r → J) :
    MTensor k J where
  dims j := Fintype.card (∀ i : { i : Fin r // x i = j }, Fin (T.dims i.1))
  entry z := T.entry fun i => ((Fintype.equivFin _).symm (z (x i))) ⟨i, rfl⟩

/-- Place an `r`-legged tensor `T : MTensor k (Fin r)` at sites `x : Fin r → X` whose range
lies inside a finite subset `S : Finset X`. -/
noncomputable def placeInFinset {X : Type*} [DecidableEq X] (S : Finset X) {r : ℕ}
    (T : MTensor k (Fin r)) (x : Fin r → X) (hx : ∀ i, x i ∈ S) : MTensor k S :=
  place T (fun i => ⟨x i, hx i⟩)

omit [Fintype J] in
/-- Placing a nonzero tensor preserves nonzeroness. -/
theorem isNonzero_place {r : ℕ} {T : MTensor k (Fin r)} (hT : T.IsNonzero)
    (x : Fin r → J) : (place T x).IsNonzero := by
  rcases hT with ⟨v, hv⟩
  refine ⟨fun j => Fintype.equivFin _ (fun i => v i.1), ?_⟩
  simpa [place] using hv

/-- Any tensor supported at a single site `a` (i.e., dimension `1` at all `j ≠ a`)
restricts to the unit tensor `oneTensor`. -/
theorem le_oneTensor_of_dims_eq_one_ne (T : MTensor k J) (a : J)
    (h1 : ∀ j, j ≠ a → T.dims j = 1) : T ≤ oneTensor := by
  let A : ∀ j : J, Matrix (Fin (T.dims j)) (Fin ((oneTensor (k := k) (J := J)).dims j)) k :=
    fun j i' _ =>
      if hja : j = a then
        T.entry fun u =>
          if hua : u = a then
            i'.cast (by rw [hja, hua])
          else
            ⟨0, by rw [h1 u hua]; exact Nat.zero_lt_one⟩
      else 1
  refine ⟨A, ?_⟩
  refine ext_mk fun x' => ?_
  dsimp only [act, oneTensor, fullDiag, diagTensor]
  let z0 : ∀ j : J, Fin (if j ∈ (Finset.univ : Finset J) then 1 else 1) :=
    fun _ => ⟨0, by simp⟩
  rw [Fintype.sum_eq_single z0]
  · have hone : ∃ v : Fin 1, ∀ j ∈ (Finset.univ : Finset J), (z0 j).val = v.val :=
      ⟨⟨0, Nat.zero_lt_one⟩, fun _ _ => rfl⟩
    simp only [hone, ↓reduceIte, mul_one]
    have hprod : (∏ j : J, A j (x' j) (z0 j)) = A a (x' a) (z0 a) := by
      refine Finset.prod_eq_single a (fun j _ hja => by simp [A, hja]) (by simp)
    rw [hprod]
    dsimp only [A]
    simp only [↓reduceDIte]
    congr 1
    funext u
    by_cases hua : u = a
    · subst hua; simp
    · simp only [hua, ↓reduceDIte]
      ext
      have hlt : (x' u).val < 1 := by rw [← h1 u hua]; exact (x' u).isLt
      simp; omega
  · intro z hz
    exfalso; apply hz; funext j; ext
    have hlt : (z j).val < 1 := by simpa using (z j).isLt
    change (z j).val = 0
    omega

/-- A tensor placed at a single site `a` restricts to `oneTensor`. -/
theorem place_const_le_oneTensor {r : ℕ} (T : MTensor k (Fin r)) (a : J) :
    place T (fun _ => a) ≤ oneTensor := by
  refine le_oneTensor_of_dims_eq_one_ne _ a fun j hja => ?_
  dsimp only [place]
  have : IsEmpty { i : Fin r // a = j } := ⟨fun ⟨_, h⟩ => hja h.symm⟩
  exact Fintype.card_unique

/-- Moving a single leg `i₀` of a placed tensor from `x i₀` to `b` costs at most one
wire `E_{x i₀, b}(T.dims i₀)` (the local contraction behind Equation 2 of the preprint). -/
theorem place_update_le_place_kron_wire {r : ℕ}
    (T : MTensor k (Fin r)) (x : Fin r → J) (i₀ : Fin r) (b : J) :
    place T (Function.update x i₀ b) ≤ place T x ⊠ₘ wire (x i₀) b (T.dims i₀) := by
  by_cases h01 : (0 : k) = 1
  · have : Subsingleton k := subsingleton_of_zero_eq_one h01
    exact ⟨fun _ => 0, ext_mk fun _ => Subsingleton.elim _ _⟩
  rcases Nat.eq_zero_or_pos (T.dims i₀) with hq0 | hq
  · refine le_of_dim_zero _ _ (j₀ := b) ?_
    dsimp only [place]
    have : IsEmpty (∀ i : { i : Fin r // Function.update x i₀ b i = b }, Fin (T.dims i.1)) :=
      ⟨fun f => Fin.elim0 ((f ⟨i₀, by simp⟩).cast hq0)⟩
    exact Fintype.card_eq_zero
  · by_cases hab : x i₀ = b
    · have hupd : Function.update x i₀ b = x := by
        funext i; by_cases hi : i = i₀ <;> simp [Function.update, hi, hab]
      rw [hupd, hab]
      exact (kron_oneTensor (place T x)).2.trans
        (kron_mono le_rfl (wire_self_equiv_one b hq).2)
    · -- Genuine move of leg `i₀` from `a := x i₀` to `b ≠ a`.
      let a := x i₀
      let q := T.dims i₀
      let x' := Function.update x i₀ b
      let cond (j : J) (i' : Fin ((place T x').dims j))
          (i : Fin ((place T x ⊠ₘ wire (k := k) a b q).dims j)) : Prop :=
        let f' := (Fintype.equivFin _).symm i'
        let f  := (Fintype.equivFin _).symm (finProdFinEquiv.symm i).1
        let w  := (finProdFinEquiv.symm i).2
        (∀ u : Fin r, (hu' : x' u = j) → (hu : x u = j) → f' ⟨u, hu'⟩ = f ⟨u, hu⟩) ∧
        (∀ ha : j = a, (f ⟨i₀, ha.symm⟩).val = w.val) ∧
        (∀ hb : j = b, (f' ⟨i₀, by simp [x', hb]⟩).val = w.val)
      let A : ∀ j : J,
          Matrix (Fin ((place T x').dims j))
                 (Fin ((place T x ⊠ₘ wire (k := k) a b q).dims j)) k :=
        fun j i' i => open Classical in if cond j i' i then 1 else 0
      refine ⟨A, ?_⟩
      refine ext_mk fun z' => ?_
      dsimp only [act, kron, wire, diagTensor]
      let g' : ∀ u : Fin r, Fin (T.dims u) :=
        fun u => ((Fintype.equivFin _).symm (z' (x' u))) ⟨u, rfl⟩
      have hgb : ∀ (j : J) (hj : x' i₀ = j),
          ((Fintype.equivFin _).symm (z' j)) ⟨i₀, hj⟩ = g' i₀ := by
        intro j hj; subst hj; rfl
      let v₀ : Fin q := g' i₀
      let z₀ : ∀ j : J, Fin ((place T x).dims j *
          (if j ∈ ({a, b} : Finset J) then q else 1)) :=
        fun j =>
          finProdFinEquiv
            (Fintype.equivFin _ (fun u => g' u.1),
             if hj : j ∈ ({a, b} : Finset J) then v₀.cast (by simp [hj]) else ⟨0, by simp [hj]⟩)
      rw [Fintype.sum_eq_single z₀]
      · have hprod : (∏ j : J, A j (z' j) (z₀ j)) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          dsimp only [A]
          classical
          have hc : cond j (z' j) (z₀ j) := by
            refine ⟨?_, ?_, ?_⟩
            · intro u hu' hu
              dsimp only [z₀]
              rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              dsimp only [g']
              subst hu'
              rfl
            · intro hja
              subst hja
              dsimp only [z₀]
              rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
                dite_eq_left_of_eq_true (eq_true (by simp : a ∈ ({a, b} : Finset J)))]
              rfl
            · intro hjb
              rcases hjb with rfl
              dsimp only [z₀]
              rw [Equiv.symm_apply_apply,
                dite_eq_left_of_eq_true (eq_true (by simp : j ∈ ({a, j} : Finset J)))]
              rw [hgb j (by simp [x'])]
              rfl
          exact ite_eq_left hc
        have hw0 : ∃ v : Fin q, ∀ j ∈ ({a, b} : Finset J),
            ((finProdFinEquiv.symm (z₀ j)).2).val = v.val := by
          refine ⟨v₀, fun j hj => ?_⟩
          dsimp only [z₀]
          rw [Equiv.symm_apply_apply, dite_eq_left_of_eq_true (eq_true hj)]
          rfl
        have hT0 : (place T x).entry (fun j => (finProdFinEquiv.symm (z₀ j)).1) =
            (place T x').entry z' := by
          dsimp only [place, z₀]
          congr 1
          funext u
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rw [hprod, one_mul, ite_eq_left hw0, mul_one, hT0]
      · intro z hz
        by_cases hw : ∃ v : Fin q, ∀ j ∈ ({a, b} : Finset J),
            ((finProdFinEquiv.symm (z j)).2).val = v.val
        · rcases hw with ⟨v, hv⟩
          by_cases hall : ∀ j : J, A j (z' j) (z j) = 1
          · exfalso; apply hz; funext j
            apply finProdFinEquiv.symm.injective
            rw [Equiv.symm_apply_apply]
            have hcond : ∀ j' : J, cond j' (z' j') (z j') := by
              intro j'
              have hj' := hall j'
              dsimp only [A] at hj'
              classical
              by_contra hnot
              rw [ite_eq_right hnot] at hj'
              exact h01 hj'
            have hvv0 : v.val = v₀.val := by
              have hbv := hv b (by simp)
              have hbc := (hcond b).2.2 rfl
              rw [hbv, hgb b (by simp [x'])] at hbc
              exact hbc.symm
            ext
            · apply congrArg Fin.val
              apply (Fintype.equivFin _).symm.injective
              rw [Equiv.symm_apply_apply]
              funext ⟨u, hu⟩
              by_cases hui : u = i₀
              · subst hui
                have hja : j = a := hu.symm
                subst hja
                ext
                have hac := (hcond a).2.1 rfl
                have hav := hv a (by simp)
                rw [hac, hav, hvv0]
              · have hu' : x' u = j := by simp [x', hui, hu]
                have huc := (hcond j).1 u hu' hu
                rw [← huc]
                dsimp only [g']
                subst hu'
                rfl
            · by_cases hj : j ∈ ({a, b} : Finset J)
              · dsimp only [z₀]
                rw [dite_eq_left_of_eq_true (eq_true hj), hv j hj, hvv0]
                rfl
              · dsimp only [z₀]
                rw [dite_eq_right_of_eq_false (eq_false hj)]
                have hlt : ((finProdFinEquiv.symm (z j)).2).val < 1 := by
                  simpa [hj] using ((finProdFinEquiv.symm (z j)).2).isLt
                change ((finProdFinEquiv.symm (z j)).2).val = 0
                omega
          · push Not at hall
            rcases hall with ⟨j, hj⟩
            have hAj0 : A j (z' j) (z j) = 0 := by
              dsimp only [A] at hj ⊢
              classical
              by_cases hc : cond j (z' j) (z j)
              · rw [ite_eq_left hc] at hj
                exact absurd rfl hj
              · exact ite_eq_right hc
            have hprod0 : (∏ i : J, A i (z' i) (z i)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) hAj0
            rw [hprod0, zero_mul]
        · rw [ite_eq_right hw, mul_zero, mul_zero]

end Algebra

end MTensor

/-! ### Multi-Party Spectral Points and Induced Geometry -/

/-- A Strassen spectral point on `J`-party tensors over `k`. -/
structure MSpectralPoint (k : Type*) (J : Type*) [CommSemiring k] [Fintype J] [DecidableEq J] where
  toFun : MTensor k J → ℝ
  mono' : ∀ {S T : MTensor k J}, S ≤ T → toFun S ≤ toFun T
  map_add' : ∀ S T : MTensor k J, toFun (S ⊕ₘ T) = toFun S + toFun T
  map_mul' : ∀ S T : MTensor k J, toFun (S ⊠ₘ T) = toFun S * toFun T
  map_one' : toFun MTensor.oneTensor = 1

namespace MSpectralPoint

section Properties

variable {k J : Type*} [CommSemiring k] [Fintype J] [DecidableEq J]

instance : FunLike (MSpectralPoint k J) (MTensor k J) ℝ where
  coe := MSpectralPoint.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : MSpectralPoint k J} (h : ∀ T, f T = g T) : f = g :=
  DFunLike.ext f g h

theorem mono (F : MSpectralPoint k J) {S T : MTensor k J} (h : S ≤ T) : F S ≤ F T := F.mono' h

theorem map_equiv (F : MSpectralPoint k J) {S T : MTensor k J} (h : S ≅ₘ T) : F S = F T :=
  le_antisymm (F.mono h.1) (F.mono h.2)

@[simp] theorem map_add (F : MSpectralPoint k J) (S T : MTensor k J) :
    F (S ⊕ₘ T) = F S + F T := F.map_add' S T

@[simp] theorem map_mul (F : MSpectralPoint k J) (S T : MTensor k J) :
    F (S ⊠ₘ T) = F S * F T := F.map_mul' S T

@[simp] theorem map_one (F : MSpectralPoint k J) : F MTensor.oneTensor = 1 := F.map_one'

@[simp] theorem map_tpow (F : MSpectralPoint k J) (T : MTensor k J) (n : ℕ) :
    F (T.tpow n) = (F T) ^ n := by
  induction n with
  | zero => simp [MTensor.tpow]
  | succ n ih => simp [MTensor.tpow, ih, pow_succ]

@[simp] theorem map_zero [Nonempty J] (F : MSpectralPoint k J) :
    F MTensor.zeroTensor = 0 := by
  have h := F.map_equiv (MTensor.zeroTensor_directSum_equiv (k := k) (J := J))
  rw [F.map_add] at h
  linarith

theorem nonneg [Nonempty J] (F : MSpectralPoint k J) (T : MTensor k J) : 0 ≤ F T := by
  rw [← F.map_zero]
  exact F.mono (MTensor.zeroTensor_le T)

@[simp] theorem map_fullDiag [Nonempty J] (F : MSpectralPoint k J) (r : ℕ) :
    F (MTensor.fullDiag r) = (r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := F.map_equiv (MTensor.fullDiag_add r 1)
    rw [F.map_add, ih, F.map_one] at h
    push_cast
    exact h.symm

theorem one_le_of_isNonzero {k : Type*} [Field k] [Nonempty J]
    (F : MSpectralPoint k J) {T : MTensor k J} (hT : T.IsNonzero) : 1 ≤ F T := by
  rw [← F.map_one]
  exact F.mono (MTensor.oneTensor_le_of_isNonzero hT)

theorem pos_of_isNonzero {k : Type*} [Field k] [Nonempty J]
    (F : MSpectralPoint k J) {T : MTensor k J} (hT : T.IsNonzero) : 0 < F T :=
  lt_of_lt_of_le zero_lt_one (F.one_le_of_isNonzero hT)

theorem one_le_diagTensor (F : MSpectralPoint k J) (S : Finset J) {q : ℕ} (hq : 0 < q) :
    1 ≤ F (MTensor.diagTensor S q) := by
  rw [← F.map_one]
  exact F.mono (MTensor.oneTensor_le_diagTensor S hq)

theorem pos_diagTensor (F : MSpectralPoint k J) (S : Finset J) {q : ℕ} (hq : 0 < q) :
    0 < F (MTensor.diagTensor S q) :=
  lt_of_lt_of_le zero_lt_one (F.one_le_diagTensor S hq)

/-! ### Log-Prices, Diagonal Prices, and Wire Pseudometric -/

/-- Spectral log-price `H_F(T) = log₂ F(T)`. -/
noncomputable def logPrice (F : MSpectralPoint k J) (T : MTensor k J) : ℝ :=
  Real.logb 2 (F T)

/-- Shared-label diagonal price `δ_F(S) = H_F(Δ_S(2))`. -/
noncomputable def diagPrice (F : MSpectralPoint k J) (S : Finset J) : ℝ :=
  F.logPrice (MTensor.diagTensor S 2)

/-- Wire distance `d_F(a, b) = H_F(E_{ab}(2))`. -/
noncomputable def wireDist (F : MSpectralPoint k J) (a b : J) : ℝ :=
  F.logPrice (MTensor.wire a b 2)

private theorem logb2_pow (x : ℝ) (n : ℕ) :
    Real.logb 2 (x ^ n) = (n : ℝ) * Real.logb 2 x := by
  simp [Real.logb, Real.log_pow, mul_div_assoc]

theorem logPrice_mono (F : MSpectralPoint k J) {S T : MTensor k J}
    (hS : 0 < F S) (h : S ≤ T) : F.logPrice S ≤ F.logPrice T :=
  Real.logb_le_logb_of_le (by norm_num) hS (F.mono h)

theorem logPrice_kron (F : MSpectralPoint k J) {S T : MTensor k J}
    (hS : F S ≠ 0) (hT : F T ≠ 0) :
    F.logPrice (S ⊠ₘ T) = F.logPrice S + F.logPrice T := by
  simp only [logPrice, F.map_mul]
  exact Real.logb_mul hS hT

theorem logPrice_one (F : MSpectralPoint k J) : F.logPrice MTensor.oneTensor = 0 := by
  simp [logPrice]

theorem logPrice_nonneg_of_isNonzero {k : Type*} [Field k] [Nonempty J]
    (F : MSpectralPoint k J) {T : MTensor k J} (hT : T.IsNonzero) :
    0 ≤ F.logPrice T := by
  rw [logPrice, ← Real.logb_one (b := 2)]
  exact Real.logb_le_logb_of_le (by norm_num) zero_lt_one (F.one_le_of_isNonzero hT)

theorem diagPrice_nonneg (F : MSpectralPoint k J) (S : Finset J) : 0 ≤ F.diagPrice S := by
  rw [diagPrice, logPrice, ← Real.logb_one (b := 2)]
  exact Real.logb_le_logb_of_le (by norm_num) zero_lt_one
    (F.one_le_diagTensor S (by norm_num))

theorem diagPrice_singleton (F : MSpectralPoint k J) (a : J) : F.diagPrice {a} = 0 := by
  rw [diagPrice, logPrice, F.map_equiv (MTensor.diagTensor_singleton_equiv_one a (by norm_num)),
    F.map_one, Real.logb_one]

theorem diagPrice_mono (F : MSpectralPoint k J) {S T : Finset J}
    (hS : S.Nonempty) (hST : S ⊆ T) : F.diagPrice S ≤ F.diagPrice T :=
  F.logPrice_mono (F.pos_diagTensor S (by norm_num)) (MTensor.diagTensor_mono_set hS hST 2)

/-- **Wire pseudometric (reflexivity)**: `d_F(a, a) = 0`. -/
@[simp] theorem wireDist_self (F : MSpectralPoint k J) (a : J) : F.wireDist a a = 0 := by
  rw [wireDist, logPrice, F.map_equiv (MTensor.wire_self_equiv_one a (by norm_num)),
    F.map_one, Real.logb_one]

/-- **Wire pseudometric (nonnegativity)**: `0 ≤ d_F(a, b)`. -/
theorem wireDist_nonneg (F : MSpectralPoint k J) (a b : J) : 0 ≤ F.wireDist a b :=
  F.diagPrice_nonneg {a, b}

/-- **Wire pseudometric (symmetry)**: `d_F(a, b) = d_F(b, a)`. -/
theorem wireDist_symm (F : MSpectralPoint k J) (a b : J) : F.wireDist a b = F.wireDist b a := by
  simp only [wireDist, MTensor.wire_symm]

/-- **Wire pseudometric (triangle inequality)**: `d_F(a, c) ≤ d_F(a, b) + d_F(b, c)`.
Proved purely from local tensor wire contraction over any commutative semiring `k`. -/
theorem wireDist_triangle (F : MSpectralPoint k J) (a b c : J) :
    F.wireDist a c ≤ F.wireDist a b + F.wireDist b c := by
  have hac_pos : 0 < F (MTensor.wire a c 2) := F.pos_diagTensor {a, c} (by norm_num)
  have hab_pos : 0 < F (MTensor.wire a b 2) := F.pos_diagTensor {a, b} (by norm_num)
  have hbc_pos : 0 < F (MTensor.wire b c 2) := F.pos_diagTensor {b, c} (by norm_num)
  calc F.wireDist a c
      ≤ F.logPrice (MTensor.wire a b 2 ⊠ₘ MTensor.wire b c 2) :=
        F.logPrice_mono hac_pos (MTensor.wire_le_wire_kron_wire a b c 2)
    _ = F.wireDist a b + F.wireDist b c :=
        F.logPrice_kron (ne_of_gt hab_pos) (ne_of_gt hbc_pos)

/-- **Diameter lower bound** (left half of Equation 1 of the preprint):
for `a, b ∈ S`, `d_F(a, b) ≤ δ_F(S)`. -/
theorem wireDist_le_diagPrice (F : MSpectralPoint k J) {S : Finset J} {a b : J}
    (ha : a ∈ S) (hb : b ∈ S) : F.wireDist a b ≤ F.diagPrice S :=
  F.logPrice_mono (F.pos_diagTensor {a, b} (by norm_num)) (MTensor.wire_le_diagTensor ha hb 2)

/-- **Shared-label scaling law** (Section 2.2 of the preprint):
for any nonempty `S : Finset J` and any `q ≥ 1`,
`H_F(Δ_S(q)) = δ_F(S) * log₂ q`. -/
theorem logPrice_diagTensor (F : MSpectralPoint k J) {S : Finset J} (hS : S.Nonempty)
    {q : ℕ} (hq : 1 ≤ q) :
    F.logPrice (MTensor.diagTensor S q) = F.diagPrice S * Real.logb 2 q := by
  set α := F.diagPrice S
  set β := F.logPrice (MTensor.diagTensor S q)
  set L := Real.logb 2 (q : ℝ)
  have hα : 0 ≤ α := F.diagPrice_nonneg S
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hL : 0 ≤ L := by
    rw [← Real.logb_one (b := 2)]
    exact Real.logb_le_logb_of_le (by norm_num) zero_lt_one hq_ge1
  have h2_pos : 0 < F (MTensor.diagTensor S 2) := F.pos_diagTensor S (by norm_num)
  have hqF_pos : 0 < F (MTensor.diagTensor S q) := F.pos_diagTensor S hq
  have hbound : ∀ n : ℕ, 0 < n → |β - α * L| ≤ α / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set k : ℕ := ⌊(n : ℝ) * L⌋₊
    have hk_le : (k : ℝ) ≤ (n : ℝ) * L := Nat.floor_le (mul_nonneg (le_of_lt hn_pos) hL)
    have hlt_k1 : (n : ℝ) * L < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2rpow : (2 : ℝ) ^ ((n : ℝ) * L) = ((q : ℝ)) ^ n := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hq_pos, Real.rpow_natCast]
    have hpow_le : 2 ^ k ≤ q ^ n := by
      have hR : ((2 ^ k : ℕ) : ℝ) ≤ ((q ^ n : ℕ) : ℝ) := by
        push_cast
        rw [← h2rpow, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
      exact_mod_cast hR
    have hpow_ge : q ^ n ≤ 2 ^ (k + 1) := by
      have hR : ((q ^ n : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
        push_cast
        rw [← h2rpow, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hlt_k1)
      exact_mod_cast hR
    have hF1 : (F (MTensor.diagTensor S 2)) ^ k ≤ (F (MTensor.diagTensor S q)) ^ n := by
      calc (F (MTensor.diagTensor S 2)) ^ k
          = F ((MTensor.diagTensor S 2).tpow k) := (F.map_tpow _ k).symm
        _ = F (MTensor.diagTensor S (2 ^ k)) := F.map_equiv (MTensor.diagTensor_tpow S 2 k)
        _ ≤ F (MTensor.diagTensor S (q ^ n)) := F.mono (MTensor.diagTensor_mono_dim hS hpow_le)
        _ = F ((MTensor.diagTensor S q).tpow n) := (F.map_equiv (MTensor.diagTensor_tpow S q n)).symm
        _ = (F (MTensor.diagTensor S q)) ^ n := F.map_tpow _ n
    have hF2 : (F (MTensor.diagTensor S q)) ^ n ≤ (F (MTensor.diagTensor S 2)) ^ (k + 1) := by
      calc (F (MTensor.diagTensor S q)) ^ n
          = F ((MTensor.diagTensor S q).tpow n) := (F.map_tpow _ n).symm
        _ = F (MTensor.diagTensor S (q ^ n)) := F.map_equiv (MTensor.diagTensor_tpow S q n)
        _ ≤ F (MTensor.diagTensor S (2 ^ (k + 1))) :=
            F.mono (MTensor.diagTensor_mono_dim hS hpow_ge)
        _ = F ((MTensor.diagTensor S 2).tpow (k + 1)) :=
            (F.map_equiv (MTensor.diagTensor_tpow S 2 (k + 1))).symm
        _ = (F (MTensor.diagTensor S 2)) ^ (k + 1) := F.map_tpow _ (k + 1)
    have hlog1 : (k : ℝ) * α ≤ (n : ℝ) * β := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos h2_pos k) hF1
      simpa only [logb2_pow, α, β, diagPrice, logPrice] using this
    have hlog2 : (n : ℝ) * β ≤ ((k : ℝ) + 1) * α := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hqF_pos n) hF2
      simpa only [logb2_pow, Nat.cast_add, Nat.cast_one, α, β, diagPrice, logPrice] using this
    have hlow : (n : ℝ) * (α * L) - α ≤ (n : ℝ) * β := by
      have : ((n : ℝ) * L - 1) * α ≤ (k : ℝ) * α :=
        mul_le_mul_of_nonneg_right (by linarith) hα
      linarith
    have hhigh : (n : ℝ) * β ≤ (n : ℝ) * (α * L) + α := by
      have : ((k : ℝ) + 1) * α ≤ ((n : ℝ) * L + 1) * α :=
        mul_le_mul_of_nonneg_right (by linarith) hα
      linarith
    rw [abs_le]
    constructor
    · rw [← neg_div, div_le_iff₀ hn_pos]; linarith
    · rw [le_div_iff₀ hn_pos]; linarith
  by_contra hne
  have hpos : 0 < |β - α * L| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (α / |β - α * L|)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero] at hn
    have : 0 ≤ α / |β - α * L| := div_nonneg hα (le_of_lt hpos)
    linarith
  have hb := hbound n hn_pos
  have h1 : α < (n : ℝ) * |β - α * L| := by
    rw [div_lt_iff₀ hpos] at hn; linarith
  have h2 : (n : ℝ) * |β - α * L| ≤ α := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn_pos)] at hb; linarith
  linarith

/-- Single-site log-price vanishes for any nonzero tensor over a field. -/
theorem logPrice_place_const {k : Type*} [Field k] [Nonempty J]
    (F : MSpectralPoint k J) {r : ℕ} {T : MTensor k (Fin r)} (hT : T.IsNonzero) (a : J) :
    F.logPrice (MTensor.place T (fun _ => a)) = 0 := by
  have hle : MTensor.place T (fun _ => a) ≤ MTensor.oneTensor :=
    MTensor.place_const_le_oneTensor T a
  have hge : MTensor.oneTensor ≤ MTensor.place T (fun _ => a) :=
    MTensor.oneTensor_le_of_isNonzero (MTensor.isNonzero_place hT _)
  rw [logPrice, F.map_equiv ⟨hle, hge⟩, F.map_one, Real.logb_one]

/-- One-sided **Lipschitz relocation inequality** (Equation 2 of the preprint):
for any nonzero tensor `T : MTensor k (Fin r)` over a field `k` and any two placements
`x, y : Fin r → J`,
`H_F(T; y) - H_F(T; x) ≤ ∑ i, d_F(x i, y i) * log₂ (T.dims i)`. -/
theorem logPrice_place_sub_le {k : Type*} [Field k] [Nonempty J]
    (F : MSpectralPoint k J) {r : ℕ} {T : MTensor k (Fin r)} (hT : T.IsNonzero)
    (x y : Fin r → J) :
    F.logPrice (MTensor.place T y) - F.logPrice (MTensor.place T x) ≤
      ∑ i : Fin r, F.wireDist (x i) (y i) * Real.logb 2 (T.dims i) := by
  have hdims_pos : ∀ i : Fin r, 1 ≤ T.dims i := by
    intro i
    rcases hT with ⟨v, _⟩
    exact Nat.succ_le_of_lt (v i).pos
  let step : ℕ → Fin r → J := fun m i => if i.val < m then y i else x i
  have hstep_zero : step 0 = x := by funext i; simp [step]
  have hstep_r : step r = y := by funext i; simp [step]
  have hstep_le : ∀ m : ℕ, (hm : m < r) →
      F.logPrice (MTensor.place T (step (m + 1))) - F.logPrice (MTensor.place T (step m)) ≤
        F.wireDist (x ⟨m, hm⟩) (y ⟨m, hm⟩) * Real.logb 2 (T.dims ⟨m, hm⟩) := by
    intro m hm
    let i₀ : Fin r := ⟨m, hm⟩
    have hupd : step (m + 1) = Function.update (step m) i₀ (y i₀) := by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [step, i₀]
      · have hne : i.val ≠ m := fun h => hi (Fin.ext h)
        have hiff : i.val < m + 1 ↔ i.val < m := by omega
        simp [step, Function.update, hi, hiff]
    have hsi : step m i₀ = x i₀ := by simp [step, i₀]
    have hle := MTensor.place_update_le_place_kron_wire T (step m) i₀ (y i₀)
    rw [← hupd, hsi] at hle
    have hpos1 : 0 < F (MTensor.place T (step (m + 1))) :=
      F.pos_of_isNonzero (MTensor.isNonzero_place hT _)
    have hpos2 : 0 < F (MTensor.place T (step m)) :=
      F.pos_of_isNonzero (MTensor.isNonzero_place hT _)
    have hposW : 0 < F (MTensor.wire (x i₀) (y i₀) (T.dims i₀)) :=
      F.pos_diagTensor {x i₀, y i₀} (hdims_pos i₀)
    have hlog := F.logPrice_mono hpos1 hle
    rw [F.logPrice_kron (ne_of_gt hpos2) (ne_of_gt hposW)] at hlog
    have hwire := F.logPrice_diagTensor (S := {x i₀, y i₀}) ⟨x i₀, by simp⟩ (hdims_pos i₀)
    change F.logPrice (MTensor.wire (x i₀) (y i₀) (T.dims i₀)) =
      F.wireDist (x i₀) (y i₀) * Real.logb 2 (T.dims i₀) at hwire
    linarith
  have htel : ∀ m : ℕ, m ≤ r →
      F.logPrice (MTensor.place T (step m)) - F.logPrice (MTensor.place T x) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < m),
          F.wireDist (x i) (y i) * Real.logb 2 (T.dims i) := by
    intro m hm
    induction m with
    | zero =>
      simp [hstep_zero]
    | succ m ih =>
      have hm_lt : m < r := Nat.lt_of_succ_le hm
      have hfilt :
          Finset.univ.filter (fun i : Fin r => i.val < m + 1) =
            insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun i : Fin r => i.val < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, hm_lt⟩ : Fin r) ∉ Finset.univ.filter (fun i : Fin r => i.val < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem]
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hstep_le m hm_lt
      linarith
  have hfinal := htel r le_rfl
  rw [hstep_r] at hfinal
  have hfilt_univ : Finset.univ.filter (fun i : Fin r => i.val < r) = Finset.univ := by
    ext i; simp
  rwa [hfilt_univ] at hfinal

/-- **Lipschitz relocation inequality** (Equation 2 of the preprint):
`|H_F(T; x) - H_F(T; y)| ≤ ∑ i, d_F(x i, y i) * log₂ (T.dims i)`. -/
theorem abs_logPrice_place_sub_le {k : Type*} [Field k] [Nonempty J]
    (F : MSpectralPoint k J) {r : ℕ} {T : MTensor k (Fin r)} (hT : T.IsNonzero)
    (x y : Fin r → J) :
    |F.logPrice (MTensor.place T x) - F.logPrice (MTensor.place T y)| ≤
      ∑ i : Fin r, F.wireDist (x i) (y i) * Real.logb 2 (T.dims i) := by
  rw [abs_le]
  constructor
  · have h := F.logPrice_place_sub_le hT x y
    linarith
  · have h := F.logPrice_place_sub_le hT y x
    have hsymm :
        (∑ i : Fin r, F.wireDist (y i) (x i) * Real.logb 2 (T.dims i)) =
        ∑ i : Fin r, F.wireDist (x i) (y i) * Real.logb 2 (T.dims i) :=
      Finset.sum_congr rfl fun i _ => by rw [F.wireDist_symm]
    linarith

end Properties

end MSpectralPoint

/-! ### Bipartite Cut Spectral Points -/

section BipartiteCut

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]

/-- Row index type for the bipartite flattening across cut `A | Aᶜ`. -/
abbrev CutRow (A : Finset J) (dims : J → ℕ) :=
  ∀ j : { j : J // j ∈ A }, Fin (dims j.1)

/-- Column index type for the bipartite flattening across cut `A | Aᶜ`. -/
abbrev CutCol (A : Finset J) (dims : J → ℕ) :=
  ∀ j : { j : J // j ∉ A }, Fin (dims j.1)

/-- Bipartite matricization (flattening) of `T : MTensor k J` across the cut `A | Aᶜ`. -/
def MTensor.cutFlatten (A : Finset J) (T : MTensor k J) :
    Matrix (CutRow A T.dims) (CutCol A T.dims) k :=
  fun r c => T.entry fun j => if hj : j ∈ A then r ⟨j, hj⟩ else c ⟨j, hj⟩

/-- Bipartite cut rank of `T` across `A | Aᶜ`. -/
noncomputable def MTensor.cutRank (A : Finset J) (T : MTensor k J) : ℕ :=
  (T.cutFlatten A).rank

/-- Equivalence splitting `∀ j : J, Fin (dims j)` across a cut `A | Aᶜ`. -/
private def cutSplitEquiv (A : Finset J) (dims : J → ℕ) :
    (∀ j : J, Fin (dims j)) ≃ CutRow A dims × CutCol A dims where
  toFun x := (fun j => x j.1, fun j => x j.1)
  invFun p j := if hj : j ∈ A then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
  left_inv x := by funext j; by_cases hj : j ∈ A <;> simp [hj]
  right_inv p := by ext ⟨j, hj⟩ <;> simp [hj]

theorem MTensor.cutFlatten_act (A : Finset J) {dims' : J → ℕ} (T : MTensor k J)
    (M : ∀ j : J, Matrix (Fin (dims' j)) (Fin (T.dims j)) k) :
    (T.act M).cutFlatten A =
      Matrix.of (fun (r' : CutRow A dims') (r : CutRow A T.dims) =>
        ∏ j : { j : J // j ∈ A }, M j.1 (r' j) (r j)) *
        T.cutFlatten A *
      Matrix.of (fun (c : CutCol A T.dims) (c' : CutCol A dims') =>
        ∏ j : { j : J // j ∉ A }, M j.1 (c' j) (c j)) := by
  ext r' c'
  simp only [cutFlatten, act, Matrix.mul_apply]
  rw [Fintype.sum_equiv (cutSplitEquiv A T.dims) _
    (fun p =>
      ((∏ j : { j : J // j ∈ A }, M j.1 (r' j) (p.1 j)) *
        T.entry (fun j => if hj : j ∈ A then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩)) *
      (∏ j : { j : J // j ∉ A }, M j.1 (c' j) (p.2 j)))]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    rfl
  · intro x
    simp only [cutSplitEquiv, Equiv.coe_fn_mk]
    have hEntry : (fun j => if hj : j ∈ A then x j else x j) = x := by
      funext j; split_ifs <;> rfl
    rw [hEntry]
    have hprod :
        (∏ j : J, M j (if hj : j ∈ A then r' ⟨j, hj⟩ else c' ⟨j, hj⟩) (x j)) =
          (∏ j : { j : J // j ∈ A }, M j.1 (r' j) (x j.1)) *
          (∏ j : { j : J // j ∉ A }, M j.1 (c' j) (x j.1)) := by
      rw [← Finset.prod_mul_prod_compl A]
      congr 1
      · rw [← Finset.prod_coe_sort A]
        refine Finset.prod_congr rfl fun j _ => by simp [j.2]
      · rw [← Finset.prod_coe_sort Aᶜ]
        refine Fintype.prod_equiv
          { toFun := fun j => ⟨j.1, Finset.mem_compl.mp j.2⟩
            invFun := fun j => ⟨j.1, Finset.mem_compl.mpr j.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun j => by
          simp [Finset.mem_compl.mp j.2]
    rw [hprod]
    ring

theorem MTensor.cutRank_mono (A : Finset J) {S T : MTensor k J} (h : S ≤ T) :
    S.cutRank A ≤ T.cutRank A := by
  rcases h with ⟨M, hS⟩
  rw [← hS, cutRank, cutRank, cutFlatten_act]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Helper equivalence partitioning a family of sum-indexed coordinates into all-left,
all-right, and mixed tuples (requires `[Nonempty ι]` so all-left and all-right are disjoint). -/
private def piFinSumEquiv {ι : Type*} [Fintype ι] [Nonempty ι] (d₁ d₂ : ι → ℕ) :
    (∀ i : ι, Fin (d₁ i + d₂ i)) ≃
      ((∀ i : ι, Fin (d₁ i)) ⊕ (∀ i : ι, Fin (d₂ i))) ⊕
        { f : ∀ i : ι, Fin (d₁ i + d₂ i) //
            ¬ (∀ i, (finSumFinEquiv.symm (f i)).isLeft) ∧
            ¬ (∀ i, (finSumFinEquiv.symm (f i)).isRight) } where
  toFun f :=
    if hL : ∀ i, (finSumFinEquiv.symm (f i)).isLeft then
      Sum.inl (Sum.inl fun i => (finSumFinEquiv.symm (f i)).getLeft (hL i))
    else if hR : ∀ i, (finSumFinEquiv.symm (f i)).isRight then
      Sum.inl (Sum.inr fun i => (finSumFinEquiv.symm (f i)).getRight (hR i))
    else
      Sum.inr ⟨f, hL, hR⟩
  invFun
    | Sum.inl (Sum.inl f₁) => fun i => finSumFinEquiv (Sum.inl (f₁ i))
    | Sum.inl (Sum.inr f₂) => fun i => finSumFinEquiv (Sum.inr (f₂ i))
    | Sum.inr fM => fM.1
  left_inv f := by
    by_cases hL : ∀ i, (finSumFinEquiv.symm (f i)).isLeft
    · dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hL)]
      funext i
      exact MTensor.finSumFinEquiv_inl_getLeft (f i) (hL i)
    · by_cases hR : ∀ i, (finSumFinEquiv.symm (f i)).isRight
      · dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_left_of_eq_true (eq_true hR)]
        funext i
        exact MTensor.finSumFinEquiv_inr_getRight (f i) (hR i)
      · dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
  right_inv x := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    rcases x with ((f₁ | f₂) | ⟨fM, hL, hR⟩)
    · have hL : ∀ i, (finSumFinEquiv.symm
          (finSumFinEquiv (Sum.inl (f₁ i) : Fin (d₁ i) ⊕ Fin (d₂ i)))).isLeft :=
        fun i => by simp
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hL)]
      congr 2; funext i; simp
    · have hL : ¬ ∀ i, (finSumFinEquiv.symm
          (finSumFinEquiv (Sum.inr (f₂ i) : Fin (d₁ i) ⊕ Fin (d₂ i)))).isLeft := by
        intro h; have := h i₀; simp at this
      have hR : ∀ i, (finSumFinEquiv.symm
          (finSumFinEquiv (Sum.inr (f₂ i) : Fin (d₁ i) ⊕ Fin (d₂ i)))).isRight :=
        fun i => by simp
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_left_of_eq_true (eq_true hR)]
      congr 2; funext i; simp
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]

theorem MTensor.cutRank_directSum (A : Finset J) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (T S : MTensor k J) :
    (T ⊕ₘ S).cutRank A = T.cutRank A + S.cutRank A := by
  have : Nonempty { j : J // j ∈ A } :=
    let ⟨a, ha⟩ := hA; ⟨⟨a, ha⟩⟩
  have : Nonempty { j : J // j ∉ A } :=
    let ⟨b, hb⟩ := hAc; ⟨⟨b, Finset.mem_compl.mp hb⟩⟩
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hAc
  have hb₀' : b₀ ∉ A := Finset.mem_compl.mp hb₀
  let eRow := piFinSumEquiv (fun j : { j : J // j ∈ A } => T.dims j.1) (fun j => S.dims j.1)
  let eCol := piFinSumEquiv (fun j : { j : J // j ∉ A } => T.dims j.1) (fun j => S.dims j.1)
  have hmat :
      ((T ⊕ₘ S).cutFlatten A).reindex eRow eCol =
        Matrix.fromBlocks
          (Matrix.fromBlocks (T.cutFlatten A) 0 0 (S.cutFlatten A)) 0 0 0 := by
    ext ((r₁ | r₂) | ⟨rM, hrL, hrR⟩) ((c₁ | c₂) | ⟨cM, hcL, hcR⟩)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, directSum,
        Matrix.fromBlocks_apply₁₁]
      have hL : ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inl r₁))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inl c₁))) ⟨j, hj⟩)).isLeft := by
        intro j; by_cases hj : j ∈ A <;> simp [hj, eRow, eCol, piFinSumEquiv]
      rw [dite_eq_left_of_eq_true (eq_true hL)]
      congr 1; funext j; by_cases hj : j ∈ A <;> simp [hj, eRow, eCol, piFinSumEquiv]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, directSum,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hL : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inl r₁))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inr c₂))) ⟨j, hj⟩)).isLeft := by
        intro h; have := h b₀; simp [hb₀', eCol, piFinSumEquiv] at this
      have hR : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inl r₁))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inr c₂))) ⟨j, hj⟩)).isRight := by
        intro h; have := h a₀; simp [ha₀, eRow, piFinSumEquiv] at this
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, directSum,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hL : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inl r₁))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inr ⟨cM, hcL, hcR⟩)) ⟨j, hj⟩)).isLeft := by
        intro h; apply hcL; intro ⟨j, hj⟩; simpa [hj, eCol, piFinSumEquiv] using h j
      have hR : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inl r₁))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inr ⟨cM, hcL, hcR⟩)) ⟨j, hj⟩)).isRight := by
        intro h; have := h a₀; simp [ha₀, eRow, piFinSumEquiv] at this
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, directSum,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hL : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inr r₂))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inl c₁))) ⟨j, hj⟩)).isLeft := by
        intro h; have := h a₀; simp [ha₀, eRow, piFinSumEquiv] at this
      have hR : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inr r₂))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inl c₁))) ⟨j, hj⟩)).isRight := by
        intro h; have := h b₀; simp [hb₀', eCol, piFinSumEquiv] at this
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, directSum,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
      have hL : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inr r₂))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inr c₂))) ⟨j, hj⟩)).isLeft := by
        intro h; have := h a₀; simp [ha₀, eRow, piFinSumEquiv] at this
      have hR : ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inr r₂))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inr c₂))) ⟨j, hj⟩)).isRight := by
        intro j; by_cases hj : j ∈ A <;> simp [hj, eRow, eCol, piFinSumEquiv]
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_left_of_eq_true (eq_true hR)]
      congr 1; funext j; by_cases hj : j ∈ A <;> simp [hj, eRow, eCol, piFinSumEquiv]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, directSum,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hL : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inr r₂))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inr ⟨cM, hcL, hcR⟩)) ⟨j, hj⟩)).isLeft := by
        intro h; have := h a₀; simp [ha₀, eRow, piFinSumEquiv] at this
      have hR : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inl (Sum.inr r₂))) ⟨j, hj⟩ else
          (eCol.symm (Sum.inr ⟨cM, hcL, hcR⟩)) ⟨j, hj⟩)).isRight := by
        intro h; apply hcR; intro ⟨j, hj⟩; simpa [hj, eCol, piFinSumEquiv] using h j
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, directSum,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hL : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inr ⟨rM, hrL, hrR⟩)) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inl c₁))) ⟨j, hj⟩)).isLeft := by
        intro h; apply hrL; intro ⟨j, hj⟩; simpa [hj, eRow, piFinSumEquiv] using h j
      have hR : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inr ⟨rM, hrL, hrR⟩)) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inl c₁))) ⟨j, hj⟩)).isRight := by
        intro h; apply hrR; intro ⟨j, hj⟩; simpa [hj, eRow, piFinSumEquiv] using h j
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, directSum,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hL : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inr ⟨rM, hrL, hrR⟩)) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inr c₂))) ⟨j, hj⟩)).isLeft := by
        intro h; apply hrL; intro ⟨j, hj⟩; simpa [hj, eRow, piFinSumEquiv] using h j
      have hR : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inr ⟨rM, hrL, hrR⟩)) ⟨j, hj⟩ else
          (eCol.symm (Sum.inl (Sum.inr c₂))) ⟨j, hj⟩)).isRight := by
        intro h; apply hrR; intro ⟨j, hj⟩; simpa [hj, eRow, piFinSumEquiv] using h j
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, directSum,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      have hL : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inr ⟨rM, hrL, hrR⟩)) ⟨j, hj⟩ else
          (eCol.symm (Sum.inr ⟨cM, hcL, hcR⟩)) ⟨j, hj⟩)).isLeft := by
        intro h; apply hrL; intro ⟨j, hj⟩; simpa [hj, eRow, piFinSumEquiv] using h j
      have hR : ¬ ∀ j : J, (finSumFinEquiv.symm (if hj : j ∈ A then
          (eRow.symm (Sum.inr ⟨rM, hrL, hrR⟩)) ⟨j, hj⟩ else
          (eCol.symm (Sum.inr ⟨cM, hcL, hcR⟩)) ⟨j, hj⟩)).isRight := by
        intro h; apply hrR; intro ⟨j, hj⟩; simpa [hj, eRow, piFinSumEquiv] using h j
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
  rw [cutRank, ← Matrix.rank_reindex eRow eCol, hmat,
    rank_fromBlocks_zero₁₂_zero₂₁, rank_fromBlocks_zero₁₂_zero₂₁,
    Matrix.rank_zero, add_zero, cutRank, cutRank]

theorem MTensor.cutRank_kron (A : Finset J) (T S : MTensor k J) :
    (T ⊠ₘ S).cutRank A = T.cutRank A * S.cutRank A := by
  let eRow : CutRow A (T ⊠ₘ S).dims ≃ CutRow A T.dims × CutRow A S.dims :=
    { toFun := fun r => (fun j => (finProdFinEquiv.symm (r j)).1,
                         fun j => (finProdFinEquiv.symm (r j)).2)
      invFun := fun p j => finProdFinEquiv (p.1 j, p.2 j)
      left_inv := fun r => by funext j; exact finProdFinEquiv.apply_symm_apply (r j)
      right_inv := fun p => by ext j <;> simp }
  let eCol : CutCol A (T ⊠ₘ S).dims ≃ CutCol A T.dims × CutCol A S.dims :=
    { toFun := fun c => (fun j => (finProdFinEquiv.symm (c j)).1,
                         fun j => (finProdFinEquiv.symm (c j)).2)
      invFun := fun p j => finProdFinEquiv (p.1 j, p.2 j)
      left_inv := fun c => by funext j; exact finProdFinEquiv.apply_symm_apply (c j)
      right_inv := fun p => by ext j <;> simp }
  have hmat :
      ((T ⊠ₘ S).cutFlatten A).reindex eRow eCol = T.cutFlatten A ⊗ₖ S.cutFlatten A := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      cutFlatten, kron]
    congr 1 <;> (congr 1; funext j; by_cases hj : j ∈ A <;> simp [hj, eRow, eCol])
  rw [cutRank, ← Matrix.rank_reindex eRow eCol, hmat, rank_kronecker, cutRank, cutRank]

theorem MTensor.cutRank_oneTensor (A : Finset J) :
    (MTensor.oneTensor : MTensor k J).cutRank A = 1 := by
  let eRow : CutRow A (MTensor.oneTensor (k := k) (J := J)).dims ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ _ => ⟨0, by simp⟩
      left_inv := fun r => by
        funext j; ext
        have hlt : (r j).val < 1 := by simpa using (r j).isLt
        change (0 : ℕ) = (r j).val
        omega
      right_inv := fun i => Fin.ext (by omega) }
  let eCol : CutCol A (MTensor.oneTensor (k := k) (J := J)).dims ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ _ => ⟨0, by simp⟩
      left_inv := fun c => by
        funext j; ext
        have hlt : (c j).val < 1 := by simpa using (c j).isLt
        change (0 : ℕ) = (c j).val
        omega
      right_inv := fun i => Fin.ext (by omega) }
  have hmat :
      ((MTensor.oneTensor : MTensor k J).cutFlatten A).reindex eRow eCol =
        (1 : Matrix (Fin 1) (Fin 1) k) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, oneTensor, fullDiag,
      diagTensor, Matrix.one_apply_eq]
    refine ite_eq_left ?_
    refine ⟨⟨0, Nat.zero_lt_one⟩, fun u _ => ?_⟩
    by_cases hu : u ∈ A <;> simp [hu, eRow, eCol]
  rw [cutRank, ← Matrix.rank_reindex eRow eCol, hmat, Matrix.rank_one, Fintype.card_fin]

/-- Exact bipartite cut rank of a shared-label diagonal `Δ_S(q)` for `q ≥ 1`:
it equals `q` if `S` crosses the cut `A | Aᶜ`, and `1` otherwise. -/
theorem MTensor.cutRank_diagTensor (A S : Finset J) {q : ℕ} (hq : 1 ≤ q) :
    (MTensor.diagTensor S q : MTensor k J).cutRank A =
      if (∃ a ∈ S, a ∈ A) ∧ (∃ b ∈ S, b ∉ A) then q else 1 := by
  by_cases hcross : (∃ a ∈ S, a ∈ A) ∧ (∃ b ∈ S, b ∉ A)
  · rw [ite_eq_left hcross]
    rcases hcross with ⟨⟨a₀, ha₀S, ha₀A⟩, ⟨b₀, hb₀S, hb₀A⟩⟩
    let PRow (r : CutRow A (diagTensor (k := k) S q).dims) : Prop :=
      ∃ v : Fin q, ∀ j : { j : J // j ∈ A }, j.1 ∈ S → (r j).val = v.val
    let PCol (c : CutCol A (diagTensor (k := k) S q).dims) : Prop :=
      ∃ v : Fin q, ∀ j : { j : J // j ∉ A }, j.1 ∈ S → (c j).val = v.val
    let eRow : CutRow A (diagTensor (k := k) S q).dims ≃
        Fin q ⊕ { r : CutRow A (diagTensor (k := k) S q).dims // ¬ PRow r } :=
      { toFun := fun r =>
          if h : PRow r then Sum.inl ((r ⟨a₀, ha₀A⟩).cast (by simp [ha₀S]))
          else Sum.inr ⟨r, h⟩
        invFun := fun
          | Sum.inl v => fun j =>
              if hj : j.1 ∈ S then v.cast (by simp [hj]) else ⟨0, by simp [hj]⟩
          | Sum.inr r => r.1
        left_inv := fun r => by
          by_cases h : PRow r
          · dsimp only
            simp only [h, ↓reduceDIte]
            rcases h with ⟨v, hv⟩
            have hva : (r ⟨a₀, ha₀A⟩).val = v.val := hv ⟨a₀, ha₀A⟩ ha₀S
            funext j; ext
            by_cases hj : j.1 ∈ S
            · simp [hj, hv j hj, hva]
            · have hlt : (r j).val < 1 := by simpa [hj] using (r j).isLt
              simp [hj]; omega
          · dsimp only
            simp only [h, ↓reduceDIte]
        right_inv := fun x => by
          rcases x with v | ⟨r, hr⟩
          · dsimp only
            have h : PRow (fun j => if hj : j.1 ∈ S then v.cast (by simp [hj]) else ⟨0, by simp [hj]⟩) :=
              ⟨v, fun j hj => by simp [hj]⟩
            simp only [h, ↓reduceDIte]
            congr 1; ext; simp [ha₀S]
          · dsimp only
            simp only [hr, ↓reduceDIte] }
    let eCol : CutCol A (diagTensor (k := k) S q).dims ≃
        Fin q ⊕ { c : CutCol A (diagTensor (k := k) S q).dims // ¬ PCol c } :=
      { toFun := fun c =>
          if h : PCol c then Sum.inl ((c ⟨b₀, hb₀A⟩).cast (by simp [hb₀S]))
          else Sum.inr ⟨c, h⟩
        invFun := fun
          | Sum.inl v => fun j =>
              if hj : j.1 ∈ S then v.cast (by simp [hj]) else ⟨0, by simp [hj]⟩
          | Sum.inr c => c.1
        left_inv := fun c => by
          by_cases h : PCol c
          · dsimp only
            simp only [h, ↓reduceDIte]
            rcases h with ⟨v, hv⟩
            have hvb : (c ⟨b₀, hb₀A⟩).val = v.val := hv ⟨b₀, hb₀A⟩ hb₀S
            funext j; ext
            by_cases hj : j.1 ∈ S
            · simp [hj, hv j hj, hvb]
            · have hlt : (c j).val < 1 := by simpa [hj] using (c j).isLt
              simp [hj]; omega
          · dsimp only
            simp only [h, ↓reduceDIte]
        right_inv := fun x => by
          rcases x with v | ⟨c, hc⟩
          · dsimp only
            have h : PCol (fun j => if hj : j.1 ∈ S then v.cast (by simp [hj]) else ⟨0, by simp [hj]⟩) :=
              ⟨v, fun j hj => by simp [hj]⟩
            simp only [h, ↓reduceDIte]
            congr 1; ext; simp [hb₀S]
          · dsimp only
            simp only [hc, ↓reduceDIte] }
    have hmat :
        ((diagTensor S q : MTensor k J).cutFlatten A).reindex eRow eCol =
          Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) k) 0 0 0 := by
      ext (v | ⟨r, hr⟩) (w | ⟨c, hc⟩)
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, diagTensor,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
        by_cases hvw : v = w
        · subst hvw
          rw [ite_eq_left rfl]
          refine ite_eq_left ?_
          refine ⟨v, fun j hjS => ?_⟩
          by_cases hjA : j ∈ A <;> simp [hjA, hjS, eRow, eCol]
        · rw [ite_eq_right hvw]
          refine ite_eq_right fun ⟨u, hu⟩ => ?_
          have h1 := hu a₀ ha₀S
          have h2 := hu b₀ hb₀S
          simp only [ha₀A, ha₀S, hb₀A, hb₀S, ↓reduceDIte, eRow, eCol, Equiv.coe_fn_symm_mk,
            Fin.val_cast] at h1 h2
          exact hvw (Fin.ext (h1.trans h2.symm))
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, diagTensor,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        refine ite_eq_right fun ⟨u, hu⟩ => ?_
        exact hc ⟨u, fun j hjS => by simpa [j.2, eCol] using hu j.1 hjS⟩
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, diagTensor,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        refine ite_eq_right fun ⟨u, hu⟩ => ?_
        exact hr ⟨u, fun j hjS => by simpa [j.2, eRow] using hu j.1 hjS⟩
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, cutFlatten, diagTensor,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        refine ite_eq_right fun ⟨u, hu⟩ => ?_
        exact hr ⟨u, fun j hjS => by simpa [j.2, eRow] using hu j.1 hjS⟩
    rw [cutRank, ← Matrix.rank_reindex eRow eCol, hmat, rank_fromBlocks_zero₁₂_zero₂₁,
      Matrix.rank_one, Matrix.rank_zero, add_zero, Fintype.card_fin]
  · simp only [hcross, ↓reduceIte]
    have hge : 1 ≤ (diagTensor S q : MTensor k J).cutRank A := by
      rw [← cutRank_oneTensor (k := k) A]
      exact cutRank_mono A (oneTensor_le_diagTensor S hq)
    have hle : (diagTensor S q : MTensor k J).cutRank A ≤ 1 := by
      rw [cutRank, ← Matrix.rank_reindex (Fintype.equivFin _) (Fintype.equivFin _)]
      by_cases h1 : ∃ a ∈ S, a ∈ A
      · have h2 : ∀ b ∈ S, b ∈ A := by
          intro b hb
          by_contra hbA
          exact hcross ⟨h1, ⟨b, hb, hbA⟩⟩
        have hcard : Fintype.card (CutCol A (diagTensor (k := k) S q).dims) = 1 := by
          rw [Fintype.card_pi]
          refine Finset.prod_eq_one fun j _ => ?_
          have hjS : j.1 ∉ S := fun h => j.2 (h2 j.1 h)
          simp [hjS]
        exact (Matrix.rank_le_width _).trans (by simp [hcard])
      · have h2 : ∀ a ∈ S, a ∉ A := by
          intro a ha haA; exact h1 ⟨a, ha, haA⟩
        have hcard : Fintype.card (CutRow A (diagTensor (k := k) S q).dims) = 1 := by
          rw [Fintype.card_pi]
          refine Finset.prod_eq_one fun j _ => ?_
          have hjS : j.1 ∉ S := fun h => h2 j.1 h j.2
          simp [hjS]
        exact (Matrix.rank_le_height _).trans (by simp [hcard])
    exact le_antisymm hle hge

/-- **Bipartite cut spectral point**: for any nontrivial partition `A | Aᶜ` of `J`,
the cut rank across `A | Aᶜ` is a genuine `MSpectralPoint k J`. -/
noncomputable def MSpectralPoint.ofCut (A : Finset J) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    MSpectralPoint k J where
  toFun T := (T.cutRank A : ℝ)
  mono' h := Nat.cast_le.mpr (MTensor.cutRank_mono A h)
  map_add' T S := by
    simp only [MTensor.cutRank_directSum A hA hAc, Nat.cast_add]
  map_mul' T S := by
    simp only [MTensor.cutRank_kron A, Nat.cast_mul]
  map_one' := by
    simp only [MTensor.cutRank_oneTensor, Nat.cast_one]

theorem MSpectralPoint.diagPrice_ofCut (A : Finset J) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (S : Finset J) :
    (MSpectralPoint.ofCut (k := k) A hA hAc).diagPrice S =
      if (∃ a ∈ S, a ∈ A) ∧ (∃ b ∈ S, b ∉ A) then 1 else 0 := by
  rw [diagPrice, logPrice]
  change Real.logb 2 (((MTensor.diagTensor (k := k) S 2).cutRank A : ℕ) : ℝ) = _
  rw [MTensor.cutRank_diagTensor A S (q := 2) (by norm_num)]
  split_ifs
  · simp
  · simp

theorem MSpectralPoint.wireDist_ofCut (A : Finset J) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (a b : J) :
    (MSpectralPoint.ofCut (k := k) A hA hAc).wireDist a b =
      if (a ∈ A ↔ b ∈ A) then 0 else 1 := by
  change (MSpectralPoint.ofCut (k := k) A hA hAc).diagPrice {a, b} = _
  rw [diagPrice_ofCut]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

end BipartiteCut

/-! ### Bridge Between Layer 1 (`Tensor3`) and Layer 2 (`MTensor k (Fin 3)`) -/

section Bridge

variable {k : Type*} [CommSemiring k]

/-- Embed a Layer 1 3-tensor `T : Tensor3 k` as a 3-party `MTensor k (Fin 3)`. -/
@[reducible]
def Tensor3.toMTensor (T : Tensor3 k) : MTensor k (Fin 3) where
  dims := ![T.dim₁, T.dim₂, T.dim₃]
  entry x := T.entry (x 0) (x 1) (x 2)

theorem Tensor3.toMTensor_act {a' b' c' : ℕ} (T : Tensor3 k)
    (A : Matrix (Fin a') (Fin T.dim₁) k)
    (B : Matrix (Fin b') (Fin T.dim₂) k)
    (C : Matrix (Fin c') (Fin T.dim₃) k) :
    (T.act A B C).toMTensor =
      T.toMTensor.act (dims' := ![a', b', c'])
        (fun j : Fin 3 =>
          match j with
          | ⟨0, _⟩ => A
          | ⟨1, _⟩ => B
          | ⟨2, _⟩ => C) := by
  refine MTensor.ext_mk fun x' => ?_
  dsimp only [toMTensor, Tensor3.act, MTensor.act]
  let e : (∀ j : Fin 3, Fin (![T.dim₁, T.dim₂, T.dim₃] j)) ≃
      (Fin T.dim₁ × Fin T.dim₂ × Fin T.dim₃) :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun ⟨i, j, l⟩ => fun
        | ⟨0, _⟩ => i
        | ⟨1, _⟩ => j
        | ⟨2, _⟩ => l
      left_inv := fun x => by funext m; fin_cases m <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  symm
  rw [Fintype.sum_equiv e _
    (fun p => A (x' 0) p.1 * B (x' 1) p.2.1 * C (x' 2) p.2.2 * T.entry p.1 p.2.1 p.2.2)]
  · simp only [Fintype.sum_prod_type]
  · intro x
    simp only [Fin.prod_univ_three, e, Equiv.coe_fn_mk]

theorem Tensor3.toMTensor_mono {S T : Tensor3 k} (h : S ≤ T) :
    S.toMTensor ≤ T.toMTensor := by
  rcases h with ⟨A, B, C, hS⟩
  rw [← hS, toMTensor_act]
  exact ⟨_, rfl⟩

theorem Tensor3.toMTensor_directSum (T S : Tensor3 k) :
    (T ⊕ₜ S).toMTensor ≅ₘ T.toMTensor ⊕ₘ S.toMTensor := by
  let e : ∀ j : Fin 3,
      Fin ((![T.dim₁ + S.dim₁, T.dim₂ + S.dim₂, T.dim₃ + S.dim₃]) j) ≃
      Fin ((![T.dim₁, T.dim₂, T.dim₃]) j + (![S.dim₁, S.dim₂, S.dim₃]) j) :=
    fun j => finCongr (by fin_cases j <;> rfl)
  refine MTensor.equiv_of_equiv e fun x => ?_
  dsimp only [toMTensor, Tensor3.directSum, MTensor.directSum]
  cases h0 : finSumFinEquiv.symm (x 0) with
  | inl a =>
    have h0e : finSumFinEquiv.symm (e 0 (x 0)) = Sum.inl a := h0
    cases h1 : finSumFinEquiv.symm (x 1) with
    | inl b =>
      have h1e : finSumFinEquiv.symm (e 1 (x 1)) = Sum.inl b := h1
      cases h2 : finSumFinEquiv.symm (x 2) with
      | inl c =>
        have h2e : finSumFinEquiv.symm (e 2 (x 2)) = Sum.inl c := h2
        have hL : ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isLeft := by
          intro j; fin_cases j
          · change (finSumFinEquiv.symm (e 0 (x 0))).isLeft = true; rw [h0e]; rfl
          · change (finSumFinEquiv.symm (e 1 (x 1))).isLeft = true; rw [h1e]; rfl
          · change (finSumFinEquiv.symm (e 2 (x 2))).isLeft = true; rw [h2e]; rfl
        rw [dite_eq_left_of_eq_true (eq_true hL)]
        rw [MTensor.getLeft_eq_of_eq_inl h0e (hL 0),
            MTensor.getLeft_eq_of_eq_inl h1e (hL 1),
            MTensor.getLeft_eq_of_eq_inl h2e (hL 2)]
      | inr c =>
        have h2e : finSumFinEquiv.symm (e 2 (x 2)) = Sum.inr c := h2
        have hL : ¬ ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isLeft := by
          intro h; have := h 2; rw [h2e] at this; cases this
        have hR : ¬ ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isRight := by
          intro h; have := h 0; rw [h0e] at this; cases this
        rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
    | inr b =>
      have h1e : finSumFinEquiv.symm (e 1 (x 1)) = Sum.inr b := h1
      have hL : ¬ ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isLeft := by
        intro h; have := h 1; rw [h1e] at this; cases this
      have hR : ¬ ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isRight := by
        intro h; have := h 0; rw [h0e] at this; cases this
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
  | inr a =>
    have h0e : finSumFinEquiv.symm (e 0 (x 0)) = Sum.inr a := h0
    cases h1 : finSumFinEquiv.symm (x 1) with
    | inl b =>
      have h1e : finSumFinEquiv.symm (e 1 (x 1)) = Sum.inl b := h1
      have hL : ¬ ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isLeft := by
        intro h; have := h 0; rw [h0e] at this; cases this
      have hR : ¬ ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isRight := by
        intro h; have := h 1; rw [h1e] at this; cases this
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
    | inr b =>
      have h1e : finSumFinEquiv.symm (e 1 (x 1)) = Sum.inr b := h1
      cases h2 : finSumFinEquiv.symm (x 2) with
      | inl c =>
        have h2e : finSumFinEquiv.symm (e 2 (x 2)) = Sum.inl c := h2
        have hL : ¬ ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isLeft := by
          intro h; have := h 0; rw [h0e] at this; cases this
        have hR : ¬ ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isRight := by
          intro h; have := h 2; rw [h2e] at this; cases this
        rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
      | inr c =>
        have h2e : finSumFinEquiv.symm (e 2 (x 2)) = Sum.inr c := h2
        have hL : ¬ ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isLeft := by
          intro h; have := h 0; rw [h0e] at this; cases this
        have hR : ∀ j : Fin 3, (finSumFinEquiv.symm (e j (x j))).isRight := by
          intro j; fin_cases j
          · change (finSumFinEquiv.symm (e 0 (x 0))).isRight = true; rw [h0e]; rfl
          · change (finSumFinEquiv.symm (e 1 (x 1))).isRight = true; rw [h1e]; rfl
          · change (finSumFinEquiv.symm (e 2 (x 2))).isRight = true; rw [h2e]; rfl
        rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_left_of_eq_true (eq_true hR)]
        rw [MTensor.getRight_eq_of_eq_inr h0e (hR 0),
            MTensor.getRight_eq_of_eq_inr h1e (hR 1),
            MTensor.getRight_eq_of_eq_inr h2e (hR 2)]

theorem Tensor3.toMTensor_kron (T S : Tensor3 k) :
    (T ⊠ₜ S).toMTensor ≅ₘ T.toMTensor ⊠ₘ S.toMTensor := by
  let e : ∀ j : Fin 3,
      Fin ((![T.dim₁ * S.dim₁, T.dim₂ * S.dim₂, T.dim₃ * S.dim₃]) j) ≃
      Fin ((![T.dim₁, T.dim₂, T.dim₃]) j * (![S.dim₁, S.dim₂, S.dim₃]) j) :=
    fun j => finCongr (by fin_cases j <;> rfl)
  refine MTensor.equiv_of_equiv e fun x => ?_
  rfl

theorem Tensor3.toMTensor_unitTensor (r : ℕ) :
    (Tensor3.unitTensor (K := k) r).toMTensor ≅ₘ MTensor.fullDiag r := by
  let e : ∀ j : Fin 3,
      Fin ((![r, r, r]) j) ≃ Fin (if j ∈ (Finset.univ : Finset (Fin 3)) then r else 1) :=
    fun j => finCongr (by fin_cases j <;> simp)
  refine MTensor.equiv_of_equiv e fun x => ?_
  dsimp only [toMTensor, Tensor3.unitTensor, MTensor.fullDiag, MTensor.diagTensor]
  have hiff :
      (x 0 = x 1 ∧ x 1 = x 2) ↔
      ∃ v : Fin r, ∀ j ∈ (Finset.univ : Finset (Fin 3)), (e j (x j)).val = v.val := by
    have hev : ∀ j : Fin 3, (e j (x j)).val = (x j).val := fun j => by
      simp only [e, finCongr_apply, Fin.val_cast]
    constructor
    · rintro ⟨h01, h12⟩
      refine ⟨x 0, fun j _ => ?_⟩
      rw [hev j]
      fin_cases j
      · rfl
      · exact congrArg Fin.val h01.symm
      · exact congrArg Fin.val (h01.trans h12).symm
    · rintro ⟨v, hv⟩
      have h0 : (x 0).val = v.val := by rw [← hev 0]; exact hv 0 (Finset.mem_univ _)
      have h1 : (x 1).val = v.val := by rw [← hev 1]; exact hv 1 (Finset.mem_univ _)
      have h2 : (x 2).val = v.val := by rw [← hev 2]; exact hv 2 (Finset.mem_univ _)
      exact ⟨Fin.ext (h0.trans h1.symm), Fin.ext (h1.trans h2.symm)⟩
  split_ifs with h₁ h₂ h₃
  · rfl
  · exact absurd (hiff.mp h₁) h₂
  · exact absurd (hiff.mpr h₃) h₁
  · rfl

/-- Pull back a 3-party `MSpectralPoint k (Fin 3)` to a Layer 1 `SpectralPoint k`. -/
def MSpectralPoint.toTensor3SpectralPoint {k : Type*} [Field k]
    (F : MSpectralPoint k (Fin 3)) : SpectralPoint k where
  toFun T := F T.toMTensor
  mono' h := F.mono (Tensor3.toMTensor_mono h)
  map_add' T S := by
    rw [F.map_equiv (Tensor3.toMTensor_directSum T S), F.map_add]
  map_mul' T S := by
    rw [F.map_equiv (Tensor3.toMTensor_kron T S), F.map_mul]
  map_one' := by
    rw [F.map_equiv (Tensor3.toMTensor_unitTensor 1)]
    exact F.map_one

end Bridge

end TensorSpectrum
