module

public import TensorSpectrum.MultiParty
public import TensorSpectrum.GaussianMeanWidth

/-!
# Spectral Spaces, Euclidean Flats, Curvature, and Preprint Main Theorems

This file formalizes the definitions and main theorem statements of Part I of
OpenAI (Nov 24, 2026), *Euclidean geometry in the asymptotic spectrum of tensors*,
with every hypothesis explicit — in particular separating the base field `k` (arbitrary
field over which tensors are defined) from the externally supplied real Hilbert space `K`.

## Main Definitions
- `HasPositiveDiam S`: a finite subset `S : Finset X` has at least two points at positive distance.
- `SpectralSpace k X`: a metric space `X` equipped with a compatible system of spectral
  log-prices `H(T; x)` for all placed tensors over `k`, such that binary wires cost `dist u v`,
  single-site nonzero tensors cost `0`, and on every finite `S ⊆ X` of positive diameter,
  `H(T; x) = δ · log₂ F_S(T)` for a single spectral point `F_S : MSpectralPoint k S` and `δ > 0`.
- `SpectralSpace.IsCongruenceInvariant`, `SpectralSpace.IsIsometryInvariant`,
  `SpectralSpace.IsJointlyConvex`, `SpectralSpace.IsPosHomogeneous`,
  `SpectralSpace.IsTranslationInvariant`, `SpectralSpace.IsReflectionInvariant`.
- `EuclideanSpectralFlat k d`: a `SpectralSpace k (EuclideanSpace ℝ (Fin d))`.
- `IsGeodesicSpace`, `IsCAT0` (Alexandrov/Bruhat–Tits squared midpoint inequality),
  `FourPointInequality`, `SatisfiesParallelogramLaw`.

## Main Preprint Theorems (Stated as Explicit `Prop` Definitions; Zero `axiom`, Zero `sorry`)
- `Theorem_1_1_EuclideanPrices k K` (Theorem 1.1 / Theorem 6.1): compatible, congruence-invariant,
  jointly convex, positively homogeneous spectral prices on an arbitrary real Hilbert space `K`
  over an arbitrary field `k`, with shared `q`-valued label price `W(S) log₂ q`.
- `Theorem_1_2_ExistenceOfSpectralFlats k` (Theorem 1.2): Euclidean spectral flats exist in every
  positive finite dimension over every field `k`.
- `Theorem_4_3_Curvature k X` (Theorem 4.3): every complete geodesic spectral space is CAT(0).
- `Lemma_4_2_NormRigidity k V` (Lemma 4.2): every finite-dimensional normed space admitting a
  spectral space structure satisfies the parallelogram law (hence is Euclidean).
- `Theorem_5_3_MeanWidthRigidity k d` (Theorem 5.3): on every Euclidean spectral flat `ℝ^d`,
  the shared `q`-valued label price is uniquely forced to be `W(S) log₂ q`.

## Main Proved Theorems (Zero `sorry`)
- `MTensor.place_fullDiag_equiv_diagTensor`: placing `Δ_{Fin r}(q)` at `x : Fin r → J` is
  restriction-equivalent to `Δ_{image x}(q)`.
- `SpectralSpace.nonneg`, `SpectralSpace.diag_scaling`, `SpectralSpace.relocation_bound`
  (Equation 2 on any spectral space).
- `twoPointSpectralSpace`: **explicit Euclidean spectral space on any two distinct points
  `u ≠ v` in any real Hilbert space `K`** (and any metric space `X`) over any field `k`,
  proving binary wire cost = `‖u - v‖`, shared `q`-valued label price = `W(S) log₂ q`,
  compatibility, and congruence invariance (`twoPointSpectralSpace_isCongruenceInvariant`).
- **Section 1.1 obstructions**:
  - `geomMean_cut_not_additive`: explicit tensor-level proof over any field `k` that the
    geometric mean of two bipartite cut ranks fails `⊕`-additivity (`2√2 ≠ 3`) even on three
    collinear points.
  - `hammingSquare_not_fourPoint` and `hammingSquare_not_isCAT0`: the `L¹`/Hamming square
    violates the four-point inequality (`8 > 4`) and hence is not CAT(0).
- **CAT(0) & Hilbert geometry**:
  - `IsCAT0.fourPointInequality`: CAT(0) midpoint inequality implies the four-point inequality.
  - `innerProductSpace_isCAT0` and `innerProductSpace_parallelogram`: every real inner product
    space is CAT(0) and satisfies the parallelogram law.
- **Seminorm algebra** (Section 6):
  - `IsCongruenceInvariant.isIsometryInvariant`, `.isTranslationInvariant`, `.isReflectionInvariant`.
  - `SpectralSpace.subadditive_of_convex_homog` and `SpectralSpace.abs_homogeneous_of_homog_refl`:
    joint convexity + positive homogeneity + reflection invariance make `x ↦ H(T; x)` a seminorm.
-/

@[expose] public section

open scoped Matrix BigOperators TensorSpectrum RealInnerProductSpace

namespace TensorSpectrum

/-! ### Placing Full Diagonals and Site Reindexing -/

section PlacementBridge

variable {k J : Type*} [CommSemiring k] [Fintype J] [DecidableEq J]

/-- Placing the `r`-party full diagonal `Δ_{Fin r}(q)` at sites `x : Fin r → J` (`r > 0`)
is restriction-equivalent to the shared-label diagonal `Δ_{image x}(q)` on `J`. -/
theorem MTensor.place_fullDiag_equiv_diagTensor {r : ℕ} (hr : 0 < r) (q : ℕ) (x : Fin r → J) :
    MTensor.place (MTensor.fullDiag (k := k) (J := Fin r) q) x ≅ₘ
      MTensor.diagTensor (Finset.univ.image x) q := by
  let S : Finset J := Finset.univ.image x
  constructor
  · -- `place (fullDiag q) x ≤ diagTensor S q` via diagonal projection at each site.
    let A : ∀ j : J,
        Matrix (Fin ((MTensor.place (MTensor.fullDiag (k := k) (J := Fin r) q) x).dims j))
               (Fin ((MTensor.diagTensor (k := k) S q).dims j)) k :=
      fun j i' i =>
        let g' := (Fintype.equivFin _).symm i'
        if ∀ u : { u : Fin r // x u = j }, (g' u).val = i.val then 1 else 0
    refine ⟨A, ?_⟩
    refine MTensor.ext_mk fun z' => ?_
    dsimp only [MTensor.act, MTensor.place, MTensor.fullDiag, MTensor.diagTensor]
    let u₀ : Fin r := ⟨0, hr⟩
    by_cases hmatch : ∃ v : Fin q, ∀ u ∈ (Finset.univ : Finset (Fin r)),
        (((Fintype.equivFin _).symm (z' (x u))) ⟨u, rfl⟩).val = v.val
    · rcases hmatch with ⟨v, hv⟩
      have hmatch' : ∃ v : Fin q, ∀ u ∈ (Finset.univ : Finset (Fin r)),
          (((Fintype.equivFin _).symm (z' (x u))) ⟨u, rfl⟩).val = v.val := ⟨v, hv⟩
      rw [ite_eq_left hmatch']
      let z₀ : ∀ j : J, Fin (if j ∈ S then q else 1) :=
        fun j => if hj : j ∈ S then v.cast (by simp [hj]) else ⟨0, by simp [hj]⟩
      rw [Fintype.sum_eq_single z₀]
      · have hprod : (∏ j : J, A j (z' j) (z₀ j)) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          dsimp only [A]
          refine ite_eq_left fun ⟨u, hu⟩ => ?_
          have hjS : j ∈ S := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
          dsimp only [z₀]
          rw [dite_eq_left_of_eq_true (eq_true hjS)]
          subst hu
          simpa using hv u (Finset.mem_univ u)
        have hz0 : ∃ w : Fin q, ∀ j ∈ S, (z₀ j).val = w.val := by
          refine ⟨v, fun j hj => ?_⟩
          dsimp only [z₀]
          rw [dite_eq_left_of_eq_true (eq_true hj)]
          rfl
        rw [hprod, ite_eq_left hz0, mul_one]
      · intro z hz
        by_cases hzS : ∃ w : Fin q, ∀ j ∈ S, (z j).val = w.val
        · rcases hzS with ⟨w, hw⟩
          by_cases hwv : w.val = v.val
          · exfalso; apply hz; funext j; ext
            dsimp only [z₀]
            by_cases hjS : j ∈ S
            · rw [dite_eq_left_of_eq_true (eq_true hjS)]
              simpa [hwv] using hw j hjS
            · rw [dite_eq_right_of_eq_false (eq_false hjS)]
              have hlt : (z j).val < 1 := by simpa [hjS] using (z j).isLt
              change (z j).val = 0
              omega
          · have hA0 : A (x u₀) (z' (x u₀)) (z (x u₀)) = 0 := by
              dsimp only [A]
              refine ite_eq_right fun hall => ?_
              have h1 := hall ⟨u₀, rfl⟩
              have h2 := hv u₀ (Finset.mem_univ u₀)
              have h3 := hw (x u₀) (Finset.mem_image.mpr ⟨u₀, Finset.mem_univ u₀, rfl⟩)
              exact hwv (h3.symm.trans (h1.symm.trans h2))
            have hprod0 : (∏ j : J, A j (z' j) (z j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ (x u₀)) hA0
            rw [hprod0, zero_mul]
        · rw [ite_eq_right hzS, mul_zero]
    · rw [ite_eq_right hmatch]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzS : ∃ w : Fin q, ∀ j ∈ S, (z j).val = w.val
      · rcases hzS with ⟨w, hw⟩
        have hex : ∃ u : Fin r, (((Fintype.equivFin _).symm (z' (x u))) ⟨u, rfl⟩).val ≠ w.val := by
          by_contra hall
          push Not at hall
          exact hmatch ⟨w, fun u _ => hall u⟩
        rcases hex with ⟨u, hu⟩
        have hAu : A (x u) (z' (x u)) (z (x u)) = 0 := by
          dsimp only [A]
          refine ite_eq_right fun hall => ?_
          have h1 := hall ⟨u, rfl⟩
          have h2 := hw (x u) (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
          exact hu (h1.trans h2)
        have hprod0 : (∏ j : J, A j (z' j) (z j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (x u)) hAu
        rw [hprod0, zero_mul]
      · rw [ite_eq_right hzS, mul_zero]
  · -- `diagTensor S q ≤ place (fullDiag q) x` via diagonal embedding at each site.
    let f : ∀ j : J,
        Fin ((MTensor.diagTensor (k := k) S q).dims j) →
        Fin ((MTensor.place (MTensor.fullDiag (k := k) (J := Fin r) q) x).dims j) :=
      fun j v =>
        Fintype.equivFin _ fun u : { u : Fin r // x u = j } =>
          v.cast (by
            have hj : j ∈ S := Finset.mem_image.mpr ⟨u.1, Finset.mem_univ u.1, u.2⟩
            simp [hj])
    refine MTensor.restrict_of_fun f fun z => ?_
    dsimp only [MTensor.diagTensor, MTensor.place, MTensor.fullDiag]
    have hiff :
        (∃ v : Fin q, ∀ j ∈ S, (z j).val = v.val) ↔
        (∃ v : Fin q, ∀ u ∈ (Finset.univ : Finset (Fin r)),
          (((Fintype.equivFin _).symm (f (x u) (z (x u)))) ⟨u, rfl⟩).val = v.val) := by
      have hfval : ∀ u : Fin r,
          (((Fintype.equivFin _).symm (f (x u) (z (x u)))) ⟨u, rfl⟩).val = (z (x u)).val := by
        intro u
        dsimp only [f]
        rw [Equiv.symm_apply_apply]
        rfl
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨v, fun u _ => by rw [hfval u]; exact hv (x u) (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)⟩
      · rintro ⟨v, hv⟩
        refine ⟨v, fun j hj => ?_⟩
        rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
        rw [← hfval u]
        exact hv u (Finset.mem_univ u)
    by_cases h1 : ∃ v : Fin q, ∀ j ∈ S, (z j).val = v.val
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]

/-- Special case: placing the 2-party binary wire `E_{0,1}(q)` at `![a, b]` is
restriction-equivalent to `MTensor.wire a b q` on `J`. -/
theorem MTensor.place_wire_equiv_wire (q : ℕ) (a b : J) :
    MTensor.place (MTensor.wire (k := k) (0 : Fin 2) 1 q) ![a, b] ≅ₘ MTensor.wire a b q := by
  have hwire2 : (MTensor.wire (k := k) (0 : Fin 2) 1 q) = MTensor.fullDiag q := by
    have huniv : ({(0 : Fin 2), 1} : Finset (Fin 2)) = Finset.univ := by decide
    simp only [MTensor.wire, MTensor.fullDiag, huniv]
  have himg : Finset.univ.image (![a, b] : Fin 2 → J) = ({a, b} : Finset J) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hwire2]
  simpa only [MTensor.wire, himg] using
    MTensor.place_fullDiag_equiv_diagTensor (k := k) (r := 2) (by norm_num) q ![a, b]

/-- Reindex a multi-party tensor along a bijection of site sets `e : J₁ ≃ J₂`. -/
@[reducible]
def MTensor.reindexSites {J₁ J₂ : Type*} (e : J₁ ≃ J₂) (T : MTensor k J₁) : MTensor k J₂ where
  dims j₂ := T.dims (e.symm j₂)
  entry z := T.entry (fun j₁ => (z (e j₁)).cast (by simp))

private theorem fin_val_eq_of_arg_eq {α : Type*} {f : α → ℕ} (g : ∀ a, Fin (f a))
    {a b : α} (h : a = b) : (g a).val = (g b).val := by
  subst h; rfl

/-- Pull back a multi-party spectral point along a bijection of site sets `e : J₁ ≃ J₂`. -/
def MSpectralPoint.comapEquiv {J₁ J₂ : Type*} [Fintype J₁] [DecidableEq J₁]
    [Fintype J₂] [DecidableEq J₂] (e : J₁ ≃ J₂) (F : MSpectralPoint k J₂) :
    MSpectralPoint k J₁ where
  toFun T := F (T.reindexSites e)
  mono' := by
    intro S T ⟨A, hA⟩
    refine F.mono ⟨fun j₂ => A (e.symm j₂), ?_⟩
    refine MTensor.ext_mk fun x' => ?_
    dsimp only [MTensor.act, MTensor.reindexSites]
    have hentry := MTensor.entry_eq_of_eq_mk hA (fun j₁ => (x' (e j₁)).cast (by simp))
    dsimp only [MTensor.act] at hentry
    rw [← hentry]
    let ePi : (∀ j₂ : J₂, Fin (T.dims (e.symm j₂))) ≃ (∀ j₁ : J₁, Fin (T.dims j₁)) :=
      { toFun := fun z j₁ => (z (e j₁)).cast (by simp)
        invFun := fun z j₂ => z (e.symm j₂)
        left_inv := fun z => by
          funext j₂; apply Fin.ext; simpa using fin_val_eq_of_arg_eq z (e.apply_symm_apply j₂)
        right_inv := fun z => by
          funext j₁; apply Fin.ext; simpa using fin_val_eq_of_arg_eq z (e.symm_apply_apply j₁) }
    refine Fintype.sum_equiv ePi _ _ fun z => ?_
    dsimp only [ePi, Equiv.coe_fn_mk]
    congr 1
    refine Fintype.prod_equiv e.symm _ _ fun j₂ => ?_
    have heq : (x' (e (e.symm j₂))).cast (by simp) = x' j₂ := by
      apply Fin.ext; simpa using fin_val_eq_of_arg_eq x' (e.apply_symm_apply j₂)
    have hzeq : (z (e (e.symm j₂))).cast (by simp) = z j₂ := by
      apply Fin.ext; simpa using fin_val_eq_of_arg_eq z (e.apply_symm_apply j₂)
    rw [heq, hzeq]
  map_add' S T := by
    rw [← F.map_add]
    refine F.map_equiv ?_
    refine MTensor.equiv_of_equiv (fun j₂ => Equiv.refl _) fun x => ?_
    dsimp only [MTensor.reindexSites, MTensor.directSum, Equiv.refl_apply]
    have hcastL : ∀ (j₂ : J₂) (j₁ : J₁) (h : e.symm j₂ = j₁),
        (finSumFinEquiv.symm ((x j₂).cast (by rw [h] : S.dims (e.symm j₂) + T.dims (e.symm j₂) = S.dims j₁ + T.dims j₁))).isLeft =
          (finSumFinEquiv.symm (x j₂)).isLeft := by
      intro j₂ j₁ h; subst h; rfl
    have hcastR : ∀ (j₂ : J₂) (j₁ : J₁) (h : e.symm j₂ = j₁),
        (finSumFinEquiv.symm ((x j₂).cast (by rw [h] : S.dims (e.symm j₂) + T.dims (e.symm j₂) = S.dims j₁ + T.dims j₁))).isRight =
          (finSumFinEquiv.symm (x j₂)).isRight := by
      intro j₂ j₁ h; subst h; rfl
    have hLiff :
        (∀ j₁ : J₁, (finSumFinEquiv.symm ((x (e j₁)).cast (by simp : S.dims (e.symm (e j₁)) + T.dims (e.symm (e j₁)) = S.dims j₁ + T.dims j₁))).isLeft) ↔
        (∀ j₂ : J₂, (finSumFinEquiv.symm (x j₂)).isLeft) := by
      constructor
      · intro h j₂
        have hj := h (e.symm j₂)
        rw [hcastL (e (e.symm j₂)) (e.symm j₂) (e.symm_apply_apply (e.symm j₂))] at hj
        have hstep : ∀ (a b : J₂), a = b → (finSumFinEquiv.symm (x a)).isLeft = (finSumFinEquiv.symm (x b)).isLeft := by
          rintro a _ rfl; rfl
        rwa [hstep _ _ (e.apply_symm_apply j₂)] at hj
      · intro h j₁
        rw [hcastL (e j₁) j₁ (e.symm_apply_apply j₁)]
        exact h (e j₁)
    have hRiff :
        (∀ j₁ : J₁, (finSumFinEquiv.symm ((x (e j₁)).cast (by simp : S.dims (e.symm (e j₁)) + T.dims (e.symm (e j₁)) = S.dims j₁ + T.dims j₁))).isRight) ↔
        (∀ j₂ : J₂, (finSumFinEquiv.symm (x j₂)).isRight) := by
      constructor
      · intro h j₂
        have hj := h (e.symm j₂)
        rw [hcastR (e (e.symm j₂)) (e.symm j₂) (e.symm_apply_apply (e.symm j₂))] at hj
        have hstep : ∀ (a b : J₂), a = b → (finSumFinEquiv.symm (x a)).isRight = (finSumFinEquiv.symm (x b)).isRight := by
          rintro a _ rfl; rfl
        rwa [hstep _ _ (e.apply_symm_apply j₂)] at hj
      · intro h j₁
        rw [hcastR (e j₁) j₁ (e.symm_apply_apply j₁)]
        exact h (e j₁)
    by_cases hL : ∀ j₂ : J₂, (finSumFinEquiv.symm (x j₂)).isLeft
    · rw [dite_eq_left_of_eq_true (eq_true (hLiff.mpr hL)),
          dite_eq_left_of_eq_true (eq_true hL)]
      congr 1; funext j₁
      have h1 : ∀ (j₂ : J₂) (j₁' : J₁) (h2 : e.symm j₂ = j₁')
          (ha : (finSumFinEquiv.symm (x j₂)).isLeft)
          (hb : (finSumFinEquiv.symm ((x j₂).cast (by rw [h2] : S.dims (e.symm j₂) + T.dims (e.symm j₂) = S.dims j₁' + T.dims j₁'))).isLeft),
          (finSumFinEquiv.symm ((x j₂).cast (by rw [h2] : S.dims (e.symm j₂) + T.dims (e.symm j₂) = S.dims j₁' + T.dims j₁'))).getLeft hb =
            ((finSumFinEquiv.symm (x j₂)).getLeft ha).cast (by rw [h2]) := by
        intro j₂ j₁' h2 ha hb; subst h2; rfl
      exact h1 (e j₁) j₁ (e.symm_apply_apply j₁) (hL (e j₁)) _
    · rw [dite_eq_right_of_eq_false (eq_false (fun h => hL (hLiff.mp h))),
          dite_eq_right_of_eq_false (eq_false hL)]
      by_cases hR : ∀ j₂ : J₂, (finSumFinEquiv.symm (x j₂)).isRight
      · rw [dite_eq_left_of_eq_true (eq_true (hRiff.mpr hR)),
            dite_eq_left_of_eq_true (eq_true hR)]
        congr 1; funext j₁
        have h1 : ∀ (j₂ : J₂) (j₁' : J₁) (h2 : e.symm j₂ = j₁')
            (ha : (finSumFinEquiv.symm (x j₂)).isRight)
            (hb : (finSumFinEquiv.symm ((x j₂).cast (by rw [h2] : S.dims (e.symm j₂) + T.dims (e.symm j₂) = S.dims j₁' + T.dims j₁'))).isRight),
            (finSumFinEquiv.symm ((x j₂).cast (by rw [h2] : S.dims (e.symm j₂) + T.dims (e.symm j₂) = S.dims j₁' + T.dims j₁'))).getRight hb =
              ((finSumFinEquiv.symm (x j₂)).getRight ha).cast (by rw [h2]) := by
          intro j₂ j₁' h2 ha hb; subst h2; rfl
        exact h1 (e j₁) j₁ (e.symm_apply_apply j₁) (hR (e j₁)) _
      · rw [dite_eq_right_of_eq_false (eq_false (fun h => hR (hRiff.mp h))),
            dite_eq_right_of_eq_false (eq_false hR)]
  map_mul' S T := by
    rw [← F.map_mul]
    refine F.map_equiv ?_
    refine MTensor.equiv_of_equiv (fun j₂ => Equiv.refl _) fun x => ?_
    dsimp only [MTensor.reindexSites, MTensor.kron, Equiv.refl_apply]
    congr 1 <;> (congr 1; funext j₁)
    · have h1 : ∀ (j₂ : J₂) (j₁' : J₁) (h2 : e.symm j₂ = j₁'),
          (finProdFinEquiv.symm ((x j₂).cast (by rw [h2] : S.dims (e.symm j₂) * T.dims (e.symm j₂) = S.dims j₁' * T.dims j₁'))).1 =
            ((finProdFinEquiv.symm (x j₂)).1).cast (by rw [h2]) := by
        intro j₂ j₁' h2; subst h2; rfl
      exact h1 (e j₁) j₁ (e.symm_apply_apply j₁)
    · have h1 : ∀ (j₂ : J₂) (j₁' : J₁) (h2 : e.symm j₂ = j₁'),
          (finProdFinEquiv.symm ((x j₂).cast (by rw [h2] : S.dims (e.symm j₂) * T.dims (e.symm j₂) = S.dims j₁' * T.dims j₁'))).2 =
            ((finProdFinEquiv.symm (x j₂)).2).cast (by rw [h2]) := by
        intro j₂ j₁' h2; subst h2; rfl
      exact h1 (e j₁) j₁ (e.symm_apply_apply j₁)
  map_one' := by
    rw [← F.map_one]
    refine F.map_equiv ?_
    refine MTensor.equiv_of_equiv (fun j₂ => finCongr (by simp)) fun x => ?_
    dsimp only [MTensor.reindexSites, MTensor.oneTensor, MTensor.fullDiag, MTensor.diagTensor]
    refine Eq.trans (ite_eq_left ?_) (ite_eq_left ?_).symm
    · refine ⟨⟨0, Nat.zero_lt_one⟩, fun j₁ _ => ?_⟩
      have hlt : (x (e j₁)).val < 1 := by
        simpa [MTensor.oneTensor, MTensor.fullDiag, MTensor.diagTensor] using (x (e j₁)).isLt
      change (x (e j₁)).val = 0
      omega
    · refine ⟨⟨0, Nat.zero_lt_one⟩, fun j₂ _ => ?_⟩
      have hlt : (x j₂).val < 1 := by
        simpa [MTensor.oneTensor, MTensor.fullDiag, MTensor.diagTensor] using (x j₂).isLt
      change (x j₂).val = 0
      omega

/-- Placing a tensor at `x : Fin r → J₁` and reindexing sites by `e : J₁ ≃ J₂`
is restriction-equivalent to placing the tensor at `e ∘ x : Fin r → J₂`. -/
theorem MTensor.reindexSites_place_equiv {J₁ J₂ : Type*} [Fintype J₁] [DecidableEq J₁]
    [Fintype J₂] [DecidableEq J₂] (e : J₁ ≃ J₂) {r : ℕ} (T : MTensor k (Fin r))
    (x : Fin r → J₁) :
    (MTensor.place T x).reindexSites e ≅ₘ MTensor.place T (e ∘ x) := by
  let fiberEquiv : ∀ j₂ : J₂,
      { i : Fin r // x i = e.symm j₂ } ≃ { i : Fin r // (e ∘ x) i = j₂ } :=
    fun j₂ =>
      { toFun := fun ⟨i, hi⟩ => ⟨i, by dsimp; rw [hi, e.apply_symm_apply]⟩
        invFun := fun ⟨i, hi⟩ => ⟨i, by dsimp at hi; rw [← hi, e.symm_apply_apply]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let piEquiv : ∀ j₂ : J₂,
      (∀ i : { i : Fin r // x i = e.symm j₂ }, Fin (T.dims i.1)) ≃
      (∀ i : { i : Fin r // (e ∘ x) i = j₂ }, Fin (T.dims i.1)) :=
    fun j₂ =>
      { toFun := fun f u => f ((fiberEquiv j₂).symm u)
        invFun := fun g u => g (fiberEquiv j₂ u)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let modeEquiv : ∀ j₂ : J₂,
      Fin ((MTensor.place T x).dims (e.symm j₂)) ≃ Fin ((MTensor.place T (e ∘ x)).dims j₂) :=
    fun j₂ => (Fintype.equivFin _).symm.trans ((piEquiv j₂).trans (Fintype.equivFin _))
  refine MTensor.equiv_of_equiv modeEquiv fun z => ?_
  dsimp only [MTensor.reindexSites, MTensor.place]
  congr 1
  funext i
  have h1 : ∀ (j₂ : J₂) (j₁ : J₁) (h2 : j₁ = e.symm j₂) (hi : x i = j₁),
      (Fintype.equivFin (∀ u : { u : Fin r // x u = j₁ }, Fin (T.dims u.1))).symm
          ((z j₂).cast (by rw [h2])) ⟨i, hi⟩ =
        (Fintype.equivFin (∀ u : { u : Fin r // (e ∘ x) u = j₂ }, Fin (T.dims u.1))).symm
          (modeEquiv j₂ (z j₂)) ⟨i, by dsimp; rw [hi, h2, e.apply_symm_apply]⟩ := by
    intro j₂ j₁ h2 hi
    subst h2
    dsimp only [modeEquiv, Equiv.trans_apply, piEquiv, fiberEquiv, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk]
    rw [Equiv.symm_apply_apply]
    rfl
  exact h1 (e (x i)) (x i) (e.symm_apply_apply (x i)).symm rfl

/-- Complementary cuts have the same bipartite cut rank (by matrix transposition). -/
theorem MTensor.cutRank_compl {k J : Type*} [Field k] [Fintype J] [DecidableEq J]
    (A : Finset J) (T : MTensor k J) :
    T.cutRank Aᶜ = T.cutRank A := by
  let eR : CutRow Aᶜ T.dims ≃ CutCol A T.dims :=
    { toFun := fun r j => r ⟨j.1, Finset.mem_compl.mpr j.2⟩
      invFun := fun c j => c ⟨j.1, Finset.mem_compl.mp j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eC : CutCol Aᶜ T.dims ≃ CutRow A T.dims :=
    { toFun := fun c j => c ⟨j.1, by simp [j.2]⟩
      invFun := fun r j => r ⟨j.1, by simpa using j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmat : (T.cutFlatten Aᶜ).reindex eR eC = (T.cutFlatten A)ᵀ := by
    ext c r
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      MTensor.cutFlatten]
    congr 1
    funext j
    by_cases hj : j ∈ A
    · have hjc : j ∉ Aᶜ := by simp [hj]
      simp [hj, hjc, eC]
    · have hjc : j ∈ Aᶜ := Finset.mem_compl.mpr hj
      simp [hj, hjc, eR]
  rw [MTensor.cutRank, ← Matrix.rank_reindex eR eC, hmat, Matrix.rank_transpose, MTensor.cutRank]

end PlacementBridge

/-! ### Spectral Spaces, Symmetry, Convexity, and Curvature Definitions -/

/-- A finite subset `S` of a metric space has positive diameter if it contains two points
at strictly positive distance. -/
def HasPositiveDiam {X : Type*} [PseudoMetricSpace X] (S : Finset X) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, 0 < dist a b

/-- A **spectral space** over a field `k` (Section 2.2 of OpenAI, Nov 24, 2026):
a metric space `X` equipped with a compatible assignment of log-prices `H(T; x)` to placed
tensors over `k` such that:
1. A binary wire placed at `(u, v)` has price `dist u v`.
2. Any nonzero tensor placed at a single site has price `0`.
3. On every finite `S ⊆ X` of positive diameter, all prices of nonzero tensors placed in `S`
   are given by `δ * log₂ F_S(T)` for a single spectral point `F_S : MSpectralPoint k S` and
   scale factor `δ > 0`. Compatibility is built in because `logPrice T x` is independent of `S`. -/
structure SpectralSpace (k : Type*) [Field k] (X : Type*) [MetricSpace X] where
  logPrice : ∀ {r : ℕ}, MTensor k (Fin r) → (Fin r → X) → ℝ
  wire_price : ∀ u v : X, logPrice (MTensor.wire (0 : Fin 2) 1 2) ![u, v] = dist u v
  singleton_price : ∀ {r : ℕ} (T : MTensor k (Fin r)), T.IsNonzero →
    ∀ a : X, logPrice T (fun _ => a) = 0
  spectral_rep : ∀ [DecidableEq X] (S : Finset X), HasPositiveDiam S →
    ∃ (F : MSpectralPoint k S) (δ : ℝ), 0 < δ ∧
      ∀ {r : ℕ} (T : MTensor k (Fin r)), T.IsNonzero →
        ∀ (x : Fin r → X) (hx : ∀ i, x i ∈ S),
          logPrice T x = δ * F.logPrice (MTensor.placeInFinset S T x hx)

/-- A **Euclidean spectral flat** of dimension `d` over a field `k`:
`ℝ^d` (with Euclidean metric) equipped with a spectral space structure. -/
abbrev EuclideanSpectralFlat (k : Type*) [Field k] (d : ℕ) :=
  SpectralSpace k (EuclideanSpace ℝ (Fin d))

namespace SpectralSpace

section BasicProperties

variable {k X : Type*} [Field k] [MetricSpace X]

/-- Congruence invariance (Theorem 1.1(3) / Theorem 6.1): for every nonzero tensor `T`,
`H(T; x)` depends on `x` only through the pairwise labeled distances `dist (x i) (x j)`. -/
def IsCongruenceInvariant (H : SpectralSpace k X) : Prop :=
  ∀ {r : ℕ} (T : MTensor k (Fin r)), T.IsNonzero →
    ∀ (x y : Fin r → X),
      (∀ i j : Fin r, dist (x i) (x j) = dist (y i) (y j)) →
      H.logPrice T x = H.logPrice T y

/-- Global isometry invariance: `H(T; f ∘ x) = H(T; x)` for every surjective isometry `f : X ≃ᵢ X`. -/
def IsIsometryInvariant (H : SpectralSpace k X) : Prop :=
  ∀ (f : X ≃ᵢ X) {r : ℕ} (T : MTensor k (Fin r)), T.IsNonzero →
    ∀ (x : Fin r → X), H.logPrice T (f ∘ x) = H.logPrice T x

theorem IsCongruenceInvariant.isIsometryInvariant {H : SpectralSpace k X}
    (hH : H.IsCongruenceInvariant) : H.IsIsometryInvariant := by
  intro f r T hT x
  exact hH T hT (f ∘ x) x fun i j => f.dist_eq (x i) (x j)

/-- On any spectral space, the scale `δ` and spectral point `F` on `S` satisfy
`δ * F.wireDist a b = dist a.1 b.1`. -/
theorem scale_mul_wireDist [DecidableEq X] (H : SpectralSpace k X) {S : Finset X}
    {F : MSpectralPoint k S} {δ : ℝ}
    (hrep : ∀ {r : ℕ} (T : MTensor k (Fin r)), T.IsNonzero →
      ∀ (x : Fin r → X) (hx : ∀ i, x i ∈ S),
        H.logPrice T x = δ * F.logPrice (MTensor.placeInFinset S T x hx))
    (a b : S) :
    δ * F.wireDist a b = dist a.1 b.1 := by
  have hwire_nz : (MTensor.wire (k := k) (0 : Fin 2) 1 2).IsNonzero := by
    refine ⟨fun _ => ⟨0, by dsimp; split_ifs <;> norm_num⟩, ?_⟩
    simp
  have hx : ∀ i : Fin 2, (![a.1, b.1] : Fin 2 → X) i ∈ S := fun i => by
    fin_cases i
    · exact a.2
    · exact b.2
  have h1 := hrep (MTensor.wire (0 : Fin 2) 1 2) hwire_nz ![a.1, b.1] hx
  rw [H.wire_price a.1 b.1] at h1
  have hfun : (fun i : Fin 2 => (⟨(![a.1, b.1] : Fin 2 → X) i, hx i⟩ : S)) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  have heq : MTensor.placeInFinset S (MTensor.wire (k := k) (0 : Fin 2) 1 2) ![a.1, b.1] hx ≅ₘ
      MTensor.wire a b 2 := by
    dsimp only [MTensor.placeInFinset]
    rw [hfun]
    exact MTensor.place_wire_equiv_wire 2 a b
  rw [h1]
  congr 1
  simp only [MSpectralPoint.wireDist, MSpectralPoint.logPrice]
  rw [F.map_equiv heq]

/-- Every nonzero placed tensor with at least one leg has nonnegative log-price in any spectral space. -/
theorem nonneg (H : SpectralSpace k X) {r : ℕ} (hr : 0 < r) {T : MTensor k (Fin r)} (hT : T.IsNonzero)
    (x : Fin r → X) : 0 ≤ H.logPrice T x := by
  classical
  let S : Finset X := Finset.univ.image x
  by_cases hdiam : HasPositiveDiam S
  · obtain ⟨F, δ, hδ, hrep⟩ := H.spectral_rep S hdiam
    have hx : ∀ i : Fin r, x i ∈ S := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have : Nonempty S := by
      rcases hdiam with ⟨a, ha, _⟩; exact ⟨⟨a, ha⟩⟩
    rw [hrep T hT x hx]
    exact mul_nonneg (le_of_lt hδ)
      (F.logPrice_nonneg_of_isNonzero (MTensor.isNonzero_place hT _))
  · let a : X := x ⟨0, hr⟩
    have hconst : x = fun _ => a := by
      funext i
      by_contra hne
      apply hdiam
      exact ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        a, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩,
        dist_pos.mpr hne⟩
    rw [hconst, H.singleton_price T hT a]

/-- **Shared-label scaling law on any spectral space**:
for any `r > 0`, `q ≥ 1`, and placement `x : Fin r → X`,
`H(Δ_{Fin r}(q); x) = H(Δ_{Fin r}(2); x) * log₂ q`. -/
theorem diag_scaling (H : SpectralSpace k X) {r : ℕ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q)
    (x : Fin r → X) :
    H.logPrice (MTensor.fullDiag q) x =
      H.logPrice (MTensor.fullDiag 2) x * Real.logb 2 q := by
  classical
  have hnz : ∀ m : ℕ, 1 ≤ m → (MTensor.fullDiag (k := k) (J := Fin r) m).IsNonzero := by
    intro m hm
    refine ⟨fun _ => ⟨0, by simp; omega⟩, ?_⟩
    dsimp only [MTensor.fullDiag, MTensor.diagTensor]
    have h1 : ∃ v : Fin m, ∀ j ∈ (Finset.univ : Finset (Fin r)), (0 : ℕ) = v.val :=
      ⟨⟨0, hm⟩, fun _ _ => rfl⟩
    rw [ite_eq_left h1]
    exact one_ne_zero
  let S : Finset X := Finset.univ.image x
  by_cases hdiam : HasPositiveDiam S
  · obtain ⟨F, δ, _, hrep⟩ := H.spectral_rep S hdiam
    have hx : ∀ i : Fin r, x i ∈ S := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hrep _ (hnz q hq) x hx, hrep _ (hnz 2 (by norm_num)) x hx]
    let xS : Fin r → S := fun i => ⟨x i, hx i⟩
    let imgS : Finset S := Finset.univ.image xS
    have himg_ne : imgS.Nonempty := ⟨xS ⟨0, hr⟩, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩⟩
    have hq_eq : F.logPrice (MTensor.placeInFinset S (MTensor.fullDiag q) x hx) =
        F.logPrice (MTensor.diagTensor imgS q) := by
      simp only [MSpectralPoint.logPrice, MTensor.placeInFinset]
      rw [F.map_equiv (MTensor.place_fullDiag_equiv_diagTensor hr q xS)]
    have h2_eq : F.logPrice (MTensor.placeInFinset S (MTensor.fullDiag 2) x hx) =
        F.diagPrice imgS := by
      simp only [MSpectralPoint.diagPrice, MSpectralPoint.logPrice, MTensor.placeInFinset]
      rw [F.map_equiv (MTensor.place_fullDiag_equiv_diagTensor hr 2 xS)]
    rw [hq_eq, h2_eq, F.logPrice_diagTensor himg_ne hq]
    ring
  · let a : X := x ⟨0, hr⟩
    have hconst : x = fun _ => a := by
      funext i
      by_contra hne
      apply hdiam
      exact ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        a, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩,
        dist_pos.mpr hne⟩
    rw [hconst, H.singleton_price _ (hnz q hq) a, H.singleton_price _ (hnz 2 (by norm_num)) a,
      zero_mul]

/-- **Lipschitz relocation inequality on any spectral space** (Equation 2 of the preprint):
`|H(T; x) - H(T; y)| ≤ ∑ i, dist (x i) (y i) * log₂ (T.dims i)`. -/
theorem relocation_bound (H : SpectralSpace k X) {r : ℕ} (hr : 0 < r)
    {T : MTensor k (Fin r)} (hT : T.IsNonzero) (x y : Fin r → X) :
    |H.logPrice T x - H.logPrice T y| ≤
      ∑ i : Fin r, dist (x i) (y i) * Real.logb 2 (T.dims i) := by
  classical
  let S : Finset X := Finset.univ.image x ∪ Finset.univ.image y
  by_cases hdiam : HasPositiveDiam S
  · obtain ⟨F, δ, hδ, hrep⟩ := H.spectral_rep S hdiam
    have hx : ∀ i : Fin r, x i ∈ S := fun i =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hy : ∀ i : Fin r, y i ∈ S := fun i =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have : Nonempty S := by rcases hdiam with ⟨a, ha, _⟩; exact ⟨⟨a, ha⟩⟩
    rw [hrep T hT x hx, hrep T hT y hy, ← mul_sub, abs_mul, abs_of_pos hδ]
    have hF := F.abs_logPrice_place_sub_le hT (fun i => ⟨x i, hx i⟩) (fun i => ⟨y i, hy i⟩)
    calc δ * |F.logPrice (MTensor.placeInFinset S T x hx) -
              F.logPrice (MTensor.placeInFinset S T y hy)|
        ≤ δ * ∑ i : Fin r, F.wireDist ⟨x i, hx i⟩ ⟨y i, hy i⟩ * Real.logb 2 (T.dims i) :=
          mul_le_mul_of_nonneg_left hF (le_of_lt hδ)
      _ = ∑ i : Fin r, (δ * F.wireDist ⟨x i, hx i⟩ ⟨y i, hy i⟩) * Real.logb 2 (T.dims i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin r, dist (x i) (y i) * Real.logb 2 (T.dims i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [H.scale_mul_wireDist hrep ⟨x i, hx i⟩ ⟨y i, hy i⟩]
  · let a : X := x ⟨0, hr⟩
    have hx_const : x = fun _ => a := by
      funext i; by_contra hne; apply hdiam
      exact ⟨x i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
        a, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩),
        dist_pos.mpr hne⟩
    have hy_const : y = fun _ => a := by
      funext i; by_contra hne; apply hdiam
      exact ⟨y i, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
        a, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩),
        dist_pos.mpr hne⟩
    rw [hx_const, hy_const, H.singleton_price T hT a, sub_self, abs_zero]
    simp

end BasicProperties

section NormedSpaceProperties

variable {k V : Type*} [Field k] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint convexity of spectral log-prices in leg positions `x : Fin r → V`. -/
def IsJointlyConvex (H : SpectralSpace k V) : Prop :=
  ∀ {r : ℕ} (T : MTensor k (Fin r)), T.IsNonzero →
    ∀ (x y : Fin r → V) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      H.logPrice T (fun i => (1 - t) • x i + t • y i) ≤
        (1 - t) * H.logPrice T x + t * H.logPrice T y

/-- Positive homogeneity of spectral log-prices under scaling: `H(T; t • x) = t * H(T; x)` for `t ≥ 0`. -/
def IsPosHomogeneous (H : SpectralSpace k V) : Prop :=
  ∀ {r : ℕ} (T : MTensor k (Fin r)), T.IsNonzero →
    ∀ (x : Fin r → V) (t : ℝ), 0 ≤ t →
      H.logPrice T (fun i => t • x i) = t * H.logPrice T x

/-- Translation invariance: shifting all legs by a common vector `v` preserves `H(T; x)`. -/
def IsTranslationInvariant (H : SpectralSpace k V) : Prop :=
  ∀ {r : ℕ} (T : MTensor k (Fin r)), T.IsNonzero →
    ∀ (x : Fin r → V) (v : V),
      H.logPrice T (fun i => x i + v) = H.logPrice T x

/-- Reflection invariance: negating all legs preserves `H(T; x)`. -/
def IsReflectionInvariant (H : SpectralSpace k V) : Prop :=
  ∀ {r : ℕ} (T : MTensor k (Fin r)), T.IsNonzero →
    ∀ (x : Fin r → V),
      H.logPrice T (fun i => - x i) = H.logPrice T x

omit [NormedSpace ℝ V] in
theorem IsCongruenceInvariant.isTranslationInvariant {H : SpectralSpace k V}
    (hH : H.IsCongruenceInvariant) : H.IsTranslationInvariant := by
  intro r T hT x v
  exact hH T hT (fun i => x i + v) x fun i j => by simp [dist_eq_norm]

omit [NormedSpace ℝ V] in
theorem IsCongruenceInvariant.isReflectionInvariant {H : SpectralSpace k V}
    (hH : H.IsCongruenceInvariant) : H.IsReflectionInvariant := by
  intro r T hT x
  exact hH T hT (fun i => - x i) x fun i j => by
    simp only [dist_eq_norm]
    rw [show -x i - -x j = -(x i - x j) by abel, norm_neg]

/-- **Seminorm subadditivity** (Section 6 of the preprint):
joint convexity + positive homogeneity imply subadditivity `H(T; x + y) ≤ H(T; x) + H(T; y)`. -/
theorem subadditive_of_convex_homog {H : SpectralSpace k V}
    (hconv : H.IsJointlyConvex) (hhom : H.IsPosHomogeneous)
    {r : ℕ} (T : MTensor k (Fin r)) (hT : T.IsNonzero) (x y : Fin r → V) :
    H.logPrice T (fun i => x i + y i) ≤ H.logPrice T x + H.logPrice T y := by
  have hmid := hconv T hT x y (1 / 2) ⟨by norm_num, by norm_num⟩
  have hsum : (fun i => (1 - (1 / 2 : ℝ)) • x i + (1 / 2 : ℝ) • y i) =
      fun i => (1 / 2 : ℝ) • (x i + y i) := by
    funext i; rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, smul_add]
  rw [hsum, hhom T hT (fun i => x i + y i) (1 / 2) (by norm_num)] at hmid
  linarith

/-- **Seminorm absolute homogeneity** (Section 6 of the preprint):
positive homogeneity + reflection invariance imply `H(T; c • x) = |c| * H(T; x)` for all `c : ℝ`. -/
theorem abs_homogeneous_of_homog_refl {H : SpectralSpace k V}
    (hhom : H.IsPosHomogeneous) (hrefl : H.IsReflectionInvariant)
    {r : ℕ} (T : MTensor k (Fin r)) (hT : T.IsNonzero) (x : Fin r → V) (c : ℝ) :
    H.logPrice T (fun i => c • x i) = |c| * H.logPrice T x := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact hhom T hT x c hc
  · rw [abs_of_nonpos hc]
    have heq : (fun i => c • x i) = fun i => -((-c) • x i) := by
      funext i; simp [neg_smul]
    rw [heq, hrefl T hT (fun i => (-c) • x i)]
    exact hhom T hT x (-c) (neg_nonneg.mpr hc)

end NormedSpaceProperties

end SpectralSpace

/-! ### Geodesic Spaces, CAT(0) Curvature, Four-Point Inequality, and Parallelogram Law -/

/-- A metric space is **geodesic** if every two points are joined by a constant-speed geodesic. -/
def IsGeodesicSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X,
    γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y

/-- **CAT(0) nonpositive curvature** via the Alexandrov / Bruhat–Tits squared midpoint inequality
(Equation `eq:cur-mid`, Section 4.2 of the preprint): every pair `x, y` has a metric midpoint `m`
satisfying `2 d(z, m)² + (1/2) d(x, y)² ≤ d(z, x)² + d(z, y)²` for all `z`. -/
def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X,
    dist x m = dist x y / 2 ∧
    dist y m = dist x y / 2 ∧
    ∀ z : X, 2 * dist z m ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- The **four-point inequality** (Equation `eq:cur-quad`, Section 4.2 of the preprint):
`d(A, C)² + d(B, D)² ≤ d(A, B)² + d(B, C)² + d(C, D)² + d(D, A)²`. -/
def FourPointInequality (X : Type*) [MetricSpace X] : Prop :=
  ∀ A B C D : X,
    dist A C ^ 2 + dist B D ^ 2 ≤
      dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2

/-- A real normed space satisfies the **parallelogram law** (Jordan–von Neumann characterization
of Euclidean / inner-product norms). -/
def SatisfiesParallelogramLaw (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ x y : V, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)

/-- Every CAT(0) metric space satisfies the four-point inequality (`curvature.tex`, line 229). -/
theorem IsCAT0.fourPointInequality {X : Type*} [MetricSpace X] (h : IsCAT0 X) :
    FourPointInequality X := by
  intro A B C D
  obtain ⟨m, _, _, hmid⟩ := h A C
  have hB := hmid B
  have hD := hmid D
  have htri : dist B D ≤ dist B m + dist D m := by
    rw [dist_comm D m]; exact dist_triangle B m D
  have hsq : dist B D ^ 2 ≤ 2 * dist B m ^ 2 + 2 * dist D m ^ 2 := by
    have h1 : dist B D ^ 2 ≤ (dist B m + dist D m) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have h2 : 0 ≤ (dist B m - dist D m) ^ 2 := sq_nonneg _
    nlinarith
  rw [dist_comm B A] at hB
  rw [dist_comm D C] at hD
  linarith

/-- Every real inner product space satisfies the parallelogram law. -/
theorem innerProductSpace_parallelogram (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] : SatisfiesParallelogramLaw K := by
  intro x y
  have h := parallelogram_law_with_norm (𝕜 := ℝ) x y
  linarith

/-- Every real inner product space is CAT(0) (with exact equality in the squared midpoint
inequality, via the parallelogram law). -/
theorem innerProductSpace_isCAT0 (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] : IsCAT0 K := by
  intro x y
  refine ⟨(1 / 2 : ℝ) • (x + y), ?_, ?_, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]
    have hsub : x - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (x - y) := by
      rw [smul_add, smul_sub]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  · rw [dist_eq_norm, dist_eq_norm]
    have hsub : y - (1 / 2 : ℝ) • (x + y) = -((1 / 2 : ℝ) • (x - y)) := by
      rw [smul_add, smul_sub]
      module
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  · intro z
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hpar := parallelogram_law_with_norm (𝕜 := ℝ) (z - x) (z - y)
    have h1 : (z - x) + (z - y) = (2 : ℝ) • (z - (1 / 2 : ℝ) • (x + y)) := by
      rw [smul_sub, smul_smul]; norm_num; module
    have h2 : (z - x) - (z - y) = -(x - y) := by abel
    rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num), norm_neg] at hpar
    nlinarith

/-! ### Explicit Statements of the Preprint's Main Theorems (Zero `axiom`, Zero `sorry`) -/

/-- **Theorem 1.1 / Theorem 6.1** (Euclidean prices on Hilbert space):
Over any field `k` and any real Hilbert space `K`, there exists a compatible,
congruence-invariant, jointly convex, positively homogeneous spectral space structure on `K`
whose binary wires cost `‖u - v‖` and whose shared `q`-valued label diagonal costs `W(S) log₂ q`.

Audit note: `k` carries only `[Field k]` (no inner product, no characteristic assumption),
while `K` carries `[NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]` externally. -/
def Theorem_1_1_EuclideanPrices (k : Type*) [Field k] (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] : Prop :=
  ∃ H : SpectralSpace k K,
    H.IsCongruenceInvariant ∧
    H.IsJointlyConvex ∧
    H.IsPosHomogeneous ∧
    ∀ [DecidableEq K] (r : ℕ) (hr : 0 < r) (q : ℕ), 1 ≤ q → ∀ (x : Fin r → K),
      H.logPrice (MTensor.fullDiag q) x =
        gaussianMeanWidthHilbert (Finset.univ.image x)
          ⟨x ⟨0, hr⟩, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩⟩ *
        Real.logb 2 q

/-- **Theorem 1.2** (Existence of Euclidean spectral flats):
Over every field `k`, there exists a Euclidean spectral flat of every positive finite dimension. -/
def Theorem_1_2_ExistenceOfSpectralFlats (k : Type*) [Field k] : Prop :=
  ∀ d : ℕ, 0 < d → Nonempty (EuclideanSpectralFlat k d)

/-- **Theorem 4.3** (Curvature of spectral spaces):
Every complete geodesic spectral space over any field `k` is CAT(0). -/
def Theorem_4_3_Curvature (k : Type*) [Field k] (X : Type*)
    [MetricSpace X] [CompleteSpace X] : Prop :=
  IsGeodesicSpace X → Nonempty (SpectralSpace k X) → IsCAT0 X

/-- **Lemma 4.2** (Norm rigidity):
Every finite-dimensional real normed space admitting a spectral space structure over any field `k`
satisfies the parallelogram law (hence its norm is induced by an inner product). -/
def Lemma_4_2_NormRigidity (k : Type*) [Field k] (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] : Prop :=
  Nonempty (SpectralSpace k V) → SatisfiesParallelogramLaw V

/-- **Theorem 5.3** (Mean-width rigidity on a Euclidean flat):
On every `d`-dimensional Euclidean spectral flat over any field `k`, the price of a shared
`q`-valued label on any placement `x : Fin r → ℝ^d` (`r > 0`, `q ≥ 1`) is forced to be
`W(image x) * log₂ q`. -/
def Theorem_5_3_MeanWidthRigidity (k : Type*) [Field k] (d : ℕ) : Prop :=
  ∀ (H : EuclideanSpectralFlat k d) (r : ℕ) (hr : 0 < r) (q : ℕ), 1 ≤ q →
    ∀ (x : Fin r → EuclideanSpace ℝ (Fin d)),
      H.logPrice (MTensor.fullDiag q) x =
        gaussianMeanWidth (Finset.univ.image x)
          ⟨x ⟨0, hr⟩, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩⟩ *
        Real.logb 2 q

/-! ### Explicit Construction: Two-Point Euclidean Spectral Space in Any Real Hilbert Space -/

section TwoPointRealization

variable {k X : Type*} [Field k] [MetricSpace X]

/-- The two-point metric subspace `{u, v} ⊆ X`. -/
abbrev TwoPt (u v : X) := ({u, v} : Set X)

@[instance_reducible]
def twoPtFintype [DecidableEq X] (u v : X) : Fintype (TwoPt u v) :=
  { elems := ({⟨u, by simp⟩, ⟨v, by simp⟩} : Finset (TwoPt u v))
    complete := fun ⟨x, hx⟩ => by
      rcases hx with rfl | rfl <;> simp }

omit [MetricSpace X] in
theorem twoPt_eq_or {u v : X} (p : TwoPt u v) :
    p = (⟨u, by simp⟩ : TwoPt u v) ∨ p = (⟨v, by simp⟩ : TwoPt u v) := by
  rcases p with ⟨xp, hxp⟩
  rcases hxp with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

/-- Explicit **two-point spectral space** on `{u, v} ⊆ X` (`u ≠ v`) over any field `k`,
realizing binary wire distance `dist u v` via the unique nontrivial bipartite cut rank
scaled by `dist u v`. -/
noncomputable def twoPointSpectralSpace [DecidableEq X] (u v : X) (huv : u ≠ v) :
    SpectralSpace k (TwoPt u v) := by
  letI : Fintype (TwoPt u v) := twoPtFintype u v
  let decTwoPt : DecidableEq (TwoPt u v) := inferInstance
  let pu : TwoPt u v := ⟨u, by simp⟩
  let pv : TwoPt u v := ⟨v, by simp⟩
  have hpuv : pu ≠ pv := fun h => huv (congrArg Subtype.val h)
  have hA : ({pu} : Finset (TwoPt u v)).Nonempty := Finset.singleton_nonempty pu
  have hAc : ({pu} : Finset (TwoPt u v))ᶜ.Nonempty := ⟨pv, by simp [Ne.symm hpuv]⟩
  let F₀ : MSpectralPoint k (TwoPt u v) := MSpectralPoint.ofCut {pu} hA hAc
  refine
    { logPrice := fun T x => dist u v * F₀.logPrice (MTensor.place T x)
      wire_price := fun a b => ?_
      singleton_price := fun T hT a => ?_
      spectral_rep := ?_ }
  · -- Binary wire between `a, b ∈ {u, v}` costs `dist a b`.
    have heq := MTensor.place_wire_equiv_wire (k := k) 2 a b
    have hlog : F₀.logPrice (MTensor.place (MTensor.wire (0 : Fin 2) 1 2) ![a, b]) =
        F₀.wireDist a b := by
      simp only [MSpectralPoint.wireDist, MSpectralPoint.logPrice]
      rw [F₀.map_equiv heq]
    rw [hlog, MSpectralPoint.wireDist_ofCut]
    rcases twoPt_eq_or a with rfl | rfl <;> rcases twoPt_eq_or b with rfl | rfl
    · simp [pu]
    · have hne : (⟨v, by simp⟩ : TwoPt u v) ∉ ({pu} : Finset (TwoPt u v)) := by
        simp [pu, Ne.symm huv]
      have hin : (⟨u, by simp⟩ : TwoPt u v) ∈ ({pu} : Finset (TwoPt u v)) := by simp [pu]
      simp only [hin, hne, iff_false, not_true_eq_false, ↓reduceIte, mul_one]
      rfl
    · have hne : (⟨v, by simp⟩ : TwoPt u v) ∉ ({pu} : Finset (TwoPt u v)) := by
        simp [pu, Ne.symm huv]
      have hin : (⟨u, by simp⟩ : TwoPt u v) ∈ ({pu} : Finset (TwoPt u v)) := by simp [pu]
      simp only [hne, hin, false_iff, not_true_eq_false, ↓reduceIte, mul_one]
      exact dist_comm u v
    · simp [pu]
  · -- Nonzero tensor at a single site has price `0`.
    have : Nonempty (TwoPt u v) := ⟨pu⟩
    rw [F₀.logPrice_place_const hT a, mul_zero]
  · -- Every positive-diameter finite subset `S ⊆ {u, v}` contains both `pu` and `pv`.
    intro instDec S hdiam
    obtain rfl : instDec = decTwoPt := Subsingleton.elim _ _
    rcases hdiam with ⟨a, haS, b, hbS, hab⟩
    have hab_ne : a ≠ b := dist_pos.mp hab
    have hpuS : pu ∈ S := by
      rcases twoPt_eq_or a with rfl | rfl
      · exact haS
      · rcases twoPt_eq_or b with rfl | rfl
        · exact hbS
        · exact absurd rfl hab_ne
    have hpvS : pv ∈ S := by
      rcases twoPt_eq_or a with rfl | rfl
      · rcases twoPt_eq_or b with rfl | rfl
        · exact absurd rfl hab_ne
        · exact hbS
      · exact haS
    let e : S ≃ TwoPt u v :=
      { toFun := Subtype.val
        invFun := fun p => ⟨p, by
          rcases twoPt_eq_or p with rfl | rfl
          · exact hpuS
          · exact hpvS⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨F₀.comapEquiv e, dist u v, dist_pos.mpr huv, fun T _ x hx => ?_⟩
    congr 1
    simp only [MSpectralPoint.logPrice]
    congr 1
    have hcomp : e ∘ (fun i => (⟨x i, hx i⟩ : S)) = x := rfl
    have heq := MTensor.reindexSites_place_equiv (k := k) e T (fun i => (⟨x i, hx i⟩ : S))
    rw [hcomp] at heq
    exact (F₀.map_equiv heq).symm

/-- The two-point spectral space is congruence-invariant (using `Matrix.rank_transpose`
when `u` and `v` are swapped). -/
theorem twoPointSpectralSpace_isCongruenceInvariant [DecidableEq X] (u v : X) (huv : u ≠ v) :
    (twoPointSpectralSpace (k := k) u v huv).IsCongruenceInvariant := by
  let : Fintype (TwoPt u v) := twoPtFintype u v
  let pu : TwoPt u v := ⟨u, by simp⟩
  let pv : TwoPt u v := ⟨v, by simp⟩
  have hpuv : pu ≠ pv := fun h => huv (congrArg Subtype.val h)
  have hA : ({pu} : Finset (TwoPt u v)).Nonempty := Finset.singleton_nonempty pu
  have hAc : ({pu} : Finset (TwoPt u v))ᶜ.Nonempty := ⟨pv, by simp [Ne.symm hpuv]⟩
  let F₀ : MSpectralPoint k (TwoPt u v) := MSpectralPoint.ofCut {pu} hA hAc
  intro r T _ x y hdist
  have hbij : ∀ i j : Fin r, x i = x j ↔ y i = y j := fun i j => by
    rw [← dist_eq_zero (x := x i) (y := x j), ← dist_eq_zero (x := y i) (y := y j), hdist i j]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hxy : x = y := funext fun i => Fin.elim0 i
    rw [hxy]
  · let i₀ : Fin r := ⟨0, hr⟩
    by_cases hsame : x i₀ = y i₀
    · -- `x` and `y` agree at `i₀`, hence everywhere on a 2-point set!
      have hxy : x = y := by
        funext i
        rcases eq_or_ne (x i) (x i₀) with hi | hi
        · rw [hi, hsame, ← (hbij i i₀).mp hi]
        · have hyi : y i ≠ y i₀ := fun h => hi ((hbij i i₀).mpr h)
          have h2 : ∀ a b c : TwoPt u v, a ≠ c → b ≠ c → a = b := fun a b c hac hbc => by
            rcases twoPt_eq_or a with rfl | rfl <;> rcases twoPt_eq_or b with rfl | rfl <;>
              rcases twoPt_eq_or c with rfl | rfl <;>
              first | rfl | exact absurd rfl hac | exact absurd rfl hbc
          exact h2 (x i) (y i) (x i₀) hi (by rwa [hsame])
      rw [hxy]
    · -- `x` and `y` are swapped everywhere: `y = swap ∘ x`.
      let swap : TwoPt u v ≃ TwoPt u v := Equiv.swap pu pv
      have hxy : y = swap ∘ x := by
        funext i
        rcases eq_or_ne (x i) (x i₀) with hi | hi
        · have hyi : y i = y i₀ := (hbij i i₀).mp hi
          rw [hyi, Function.comp_apply, hi]
          rcases twoPt_eq_or (x i₀) with hx0 | hx0 <;>
            rcases twoPt_eq_or (y i₀) with hy0 | hy0
          all_goals
            rw [hx0, hy0] at hsame; rw [hx0, hy0]
            first | exact absurd rfl hsame | simp [swap, pu, pv]
        · have hyi : y i ≠ y i₀ := fun h => hi ((hbij i i₀).mpr h)
          rw [Function.comp_apply]
          rcases twoPt_eq_or (x i) with hxi | hxi <;>
            rcases twoPt_eq_or (x i₀) with hx0 | hx0 <;>
            rcases twoPt_eq_or (y i) with hyi' | hyi' <;>
            rcases twoPt_eq_or (y i₀) with hy0 | hy0
          all_goals
            rw [hxi, hx0] at hi; rw [hyi', hy0] at hyi; rw [hx0, hy0] at hsame
            rw [hxi, hyi']
            first | exact absurd rfl hi | exact absurd rfl hyi |
              exact absurd rfl hsame | simp [swap, pu, pv]
      -- Now use `MTensor.cutRank_compl` to show `swap` preserves `ofCut {pu}`!
      change dist u v * F₀.logPrice (MTensor.place T x) =
        dist u v * F₀.logPrice (MTensor.place T y)
      congr 1
      rw [hxy]
      simp only [MSpectralPoint.logPrice]
      congr 1
      have heq := MTensor.reindexSites_place_equiv (k := k) swap T x
      rw [← F₀.map_equiv heq]
      change (((MTensor.place T x).cutRank ({pu} : Finset (TwoPt u v)) : ℕ) : ℝ) =
        ((((MTensor.place T x).reindexSites swap).cutRank ({pu} : Finset (TwoPt u v)) : ℕ) : ℝ)
      congr 1
      have hcompl : ({pu} : Finset (TwoPt u v))ᶜ = {pv} := by
        ext p
        rcases twoPt_eq_or p with rfl | rfl
        · simp [pu, pv, hpuv]
        · simp [pu, pv, Ne.symm hpuv]
      rw [← MTensor.cutRank_compl ({pu} : Finset (TwoPt u v)), hcompl]
      let T' := MTensor.place T x
      let eR : CutRow ({pv} : Finset (TwoPt u v)) T'.dims ≃
          CutRow ({pu} : Finset (TwoPt u v)) (T'.reindexSites swap).dims :=
        { toFun := fun r j => r ⟨swap.symm j.1, by
            have hj : j.1 = pu := Finset.mem_singleton.mp j.2
            simp [hj, swap, pu, pv]⟩
          invFun := fun r j => (r ⟨swap j.1, by
            have hj : j.1 = pv := Finset.mem_singleton.mp j.2
            simp [hj, swap, pu, pv]⟩).cast (by simp)
          left_inv := fun r => by
            funext j; apply Fin.ext
            simpa using fin_val_eq_of_arg_eq r (Subtype.ext (swap.symm_apply_apply j.1))
          right_inv := fun r => by
            funext j; apply Fin.ext
            simpa using fin_val_eq_of_arg_eq r (Subtype.ext (swap.apply_symm_apply j.1)) }
      let eC : CutCol ({pv} : Finset (TwoPt u v)) T'.dims ≃
          CutCol ({pu} : Finset (TwoPt u v)) (T'.reindexSites swap).dims :=
        { toFun := fun c j => c ⟨swap.symm j.1, by
            have hj : j.1 ≠ pu := by simpa using j.2
            intro h
            have : swap.symm j.1 = pv := Finset.mem_singleton.mp h
            apply hj
            have := congrArg swap this
            simpa [swap] using this⟩
          invFun := fun c j => (c ⟨swap j.1, by
            have hj : j.1 ≠ pv := by simpa using j.2
            intro h
            have : swap j.1 = pu := Finset.mem_singleton.mp h
            apply hj
            have := congrArg swap.symm this
            simpa [swap] using this⟩).cast (by simp)
          left_inv := fun c => by
            funext j; apply Fin.ext
            simpa using fin_val_eq_of_arg_eq c (Subtype.ext (swap.symm_apply_apply j.1))
          right_inv := fun c => by
            funext j; apply Fin.ext
            simpa using fin_val_eq_of_arg_eq c (Subtype.ext (swap.apply_symm_apply j.1)) }
      have hmat : (T'.cutFlatten {pv}).reindex eR eC = (T'.reindexSites swap).cutFlatten {pu} := by
        ext r c
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, MTensor.cutFlatten,
          MTensor.reindexSites]
        congr 1
        funext j
        rcases twoPt_eq_or j with rfl | rfl
        · have h1 : (⟨u, by simp⟩ : TwoPt u v) ∉ ({pv} : Finset (TwoPt u v)) := by
            simp [pv, huv]
          have h2 : swap ⟨u, by simp⟩ ∉ ({pu} : Finset (TwoPt u v)) := by
            simp [swap, pu, pv, Ne.symm huv]
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
          rfl
        · have h1 : (⟨v, by simp⟩ : TwoPt u v) ∈ ({pv} : Finset (TwoPt u v)) := by
            simp [pv]
          have h2 : swap ⟨v, by simp⟩ ∈ ({pu} : Finset (TwoPt u v)) := by
            simp [swap, pu, pv]
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
          rfl
      rw [MTensor.cutRank, MTensor.cutRank, ← Matrix.rank_reindex eR eC, hmat]

/-- On any two distinct points `u ≠ v` in ANY real Hilbert space `K`, the explicit two-point
spectral space realizes the exact Gaussian mean-width shared-label formula
`H(Δ_{Fin r}(q); x) = W(image x) * log₂ q` for every `r > 0`, `q ≥ 1`, and placement `x`. -/
theorem twoPointSpectralSpace_hilbert_diag {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [DecidableEq K] (u v : K) (huv : u ≠ v)
    {r : ℕ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q) (x : Fin r → TwoPt u v) :
    (twoPointSpectralSpace (k := k) u v huv).logPrice (MTensor.fullDiag q) x =
      gaussianMeanWidthHilbert (Finset.univ.image (fun i => (x i).1))
        ⟨(x ⟨0, hr⟩).1, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩⟩ *
      Real.logb 2 q := by
  let : Fintype (TwoPt u v) := twoPtFintype u v
  let pu : TwoPt u v := ⟨u, by simp⟩
  let pv : TwoPt u v := ⟨v, by simp⟩
  have hpuv : pu ≠ pv := fun h => huv (congrArg Subtype.val h)
  have hA : ({pu} : Finset (TwoPt u v)).Nonempty := Finset.singleton_nonempty pu
  have hAc : ({pu} : Finset (TwoPt u v))ᶜ.Nonempty := ⟨pv, by simp [Ne.symm hpuv]⟩
  let F₀ : MSpectralPoint k (TwoPt u v) := MSpectralPoint.ofCut {pu} hA hAc
  rw [(twoPointSpectralSpace (k := k) u v huv).diag_scaling hr hq x]
  congr 1
  change dist u v * F₀.logPrice (MTensor.place (MTensor.fullDiag 2) x) = _
  rw [dist_eq_norm]
  have heq := MTensor.place_fullDiag_equiv_diagTensor (k := k) hr 2 x
  have hlog : F₀.logPrice (MTensor.place (MTensor.fullDiag 2) x) =
      F₀.diagPrice (Finset.univ.image x) := by
    simp only [MSpectralPoint.diagPrice, MSpectralPoint.logPrice]
    rw [F₀.map_equiv heq]
  rw [hlog, MSpectralPoint.diagPrice_ofCut]
  by_cases hcross : (∃ a ∈ Finset.univ.image x, a ∈ ({pu} : Finset (TwoPt u v))) ∧
      (∃ b ∈ Finset.univ.image x, b ∉ ({pu} : Finset (TwoPt u v)))
  · rw [ite_eq_left hcross, mul_one]
    have himg : Finset.univ.image (fun i => (x i).1) = ({u, v} : Finset K) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; exact (x i).2
      · rintro (rfl | rfl)
        · rcases hcross.1 with ⟨a, ha, hapu⟩
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
          exact ⟨i, congrArg Subtype.val (Finset.mem_singleton.mp hapu)⟩
        · rcases hcross.2 with ⟨b, hb, hbpu⟩
          rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
          rcases (x i).2 with hxu | hxv
          · exact absurd (Finset.mem_singleton.mpr (Subtype.ext hxu)) hbpu
          · exact ⟨i, hxv⟩
    have hconv :
        gaussianMeanWidthHilbert (Finset.univ.image (fun i => (x i).1))
          ⟨(x ⟨0, hr⟩).1, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩⟩ =
        gaussianMeanWidthHilbert ({u, v} : Finset K) (by simp) := by
      simp only [himg]
    rw [hconv, gaussianMeanWidthHilbert_pair]
  · rw [ite_eq_right hcross, mul_zero]
    let a₀ : K := (x ⟨0, hr⟩).1
    have himg : Finset.univ.image (fun i => (x i).1) = {a₀} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        by_contra hne
        rcases twoPt_eq_or (x i) with hxi | hxi <;> rcases twoPt_eq_or (x ⟨0, hr⟩) with hx0 | hx0
        · exact hne (by simp [a₀, hxi, hx0])
        · exact hcross ⟨⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
            by simp [pu, hxi]⟩,
            ⟨x ⟨0, hr⟩, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩,
            by simp [pu, hx0, Ne.symm huv]⟩⟩
        · exact hcross ⟨⟨x ⟨0, hr⟩, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩,
            by simp [pu, hx0]⟩,
            ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
            by simp [pu, hxi, Ne.symm huv]⟩⟩
        · exact hne (by simp [a₀, hxi, hx0])
      · rintro rfl; exact ⟨⟨0, hr⟩, rfl⟩
    have hconv :
        gaussianMeanWidthHilbert (Finset.univ.image (fun i => (x i).1))
          ⟨(x ⟨0, hr⟩).1, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩⟩ =
        gaussianMeanWidthHilbert ({a₀} : Finset K) (Finset.singleton_nonempty a₀) := by
      simp only [himg]
    rw [hconv, gaussianMeanWidthHilbert_singleton]

end TwoPointRealization

/-! ### Section 1.1 Obstructions: Cut-Average Non-Additivity & Hamming Square Failure -/

section Obstructions

/-- **Tensor-level obstruction to averaging cuts** (Section 1.1 of the preprint):
Even on three sites `Fin 3` over any field `k`, taking the geometric mean of the two cut ranks
across `{0} | {1, 2}` and `{0, 1} | {2}` violates `⊕`-additivity on `U = E_{0,1}(2)` and
`V = E_{1,2}(2)`: `√(2·1) + √(1·2) = 2√2 ≠ 3 = √(3·3)`.

This explains why even a 1D Euclidean spectral flat on 3 collinear points `{0, 1, 2} ⊂ ℝ`
cannot be built by averaging bipartite cut ranks, and why Strassen's Positivstellensatz /
geodesic extension (Theorem 3.1) is genuinely required. -/
theorem geomMean_cut_not_additive (k : Type*) [Field k] :
    let U : MTensor k (Fin 3) := MTensor.wire 0 1 2
    let V : MTensor k (Fin 3) := MTensor.wire 1 2 2
    let A₁ : Finset (Fin 3) := {0}
    let A₂ : Finset (Fin 3) := {0, 1}
    let g := fun T : MTensor k (Fin 3) =>
      Real.sqrt ((T.cutRank A₁ : ℝ) * (T.cutRank A₂ : ℝ))
    g (U ⊕ₘ V) ≠ g U + g V := by
  intro U V A₁ A₂ g
  have hA₁ : A₁.Nonempty := ⟨0, by simp [A₁]⟩
  have hA₁c : A₁ᶜ.Nonempty := ⟨1, by simp [A₁]⟩
  have hA₂ : A₂.Nonempty := ⟨0, by simp [A₂]⟩
  have hA₂c : A₂ᶜ.Nonempty := ⟨2, by simp [A₂]⟩
  have hU1 : U.cutRank A₁ = 2 := by
    dsimp only [U, MTensor.wire]
    rw [MTensor.cutRank_diagTensor A₁ {0, 1} (q := 2) (by norm_num)]
    have hc : (∃ a ∈ ({0, 1} : Finset (Fin 3)), a ∈ A₁) ∧
        (∃ b ∈ ({0, 1} : Finset (Fin 3)), b ∉ A₁) :=
      ⟨⟨0, by simp, by simp [A₁]⟩, ⟨1, by simp, by simp [A₁]⟩⟩
    exact ite_eq_left hc
  have hU2 : U.cutRank A₂ = 1 := by
    dsimp only [U, MTensor.wire]
    rw [MTensor.cutRank_diagTensor A₂ {0, 1} (q := 2) (by norm_num)]
    have hnc : ¬ ((∃ a ∈ ({0, 1} : Finset (Fin 3)), a ∈ A₂) ∧
        (∃ b ∈ ({0, 1} : Finset (Fin 3)), b ∉ A₂)) := by
      rintro ⟨_, ⟨b, hb, hbA⟩⟩
      simp [A₂] at hb hbA
      omega
    exact ite_eq_right hnc
  have hV1 : V.cutRank A₁ = 1 := by
    dsimp only [V, MTensor.wire]
    rw [MTensor.cutRank_diagTensor A₁ {1, 2} (q := 2) (by norm_num)]
    have hnc : ¬ ((∃ a ∈ ({1, 2} : Finset (Fin 3)), a ∈ A₁) ∧
        (∃ b ∈ ({1, 2} : Finset (Fin 3)), b ∉ A₁)) := by
      rintro ⟨⟨a, ha, haA⟩, _⟩
      simp [A₁] at ha haA
      omega
    exact ite_eq_right hnc
  have hV2 : V.cutRank A₂ = 2 := by
    dsimp only [V, MTensor.wire]
    rw [MTensor.cutRank_diagTensor A₂ {1, 2} (q := 2) (by norm_num)]
    have hc : (∃ a ∈ ({1, 2} : Finset (Fin 3)), a ∈ A₂) ∧
        (∃ b ∈ ({1, 2} : Finset (Fin 3)), b ∉ A₂) :=
      ⟨⟨1, by simp, by simp [A₂]⟩, ⟨2, by simp, by simp [A₂]⟩⟩
    exact ite_eq_left hc
  have hS1 : (U ⊕ₘ V).cutRank A₁ = 3 := by
    rw [MTensor.cutRank_directSum A₁ hA₁ hA₁c, hU1, hV1]
  have hS2 : (U ⊕ₘ V).cutRank A₂ = 3 := by
    rw [MTensor.cutRank_directSum A₂ hA₂ hA₂c, hU2, hV2]
  dsimp only [g]
  rw [hS1, hS2, hU1, hU2, hV1, hV2]
  intro heq
  have hsq := congrArg (fun t : ℝ => t ^ 2) heq
  have hlhs : (Real.sqrt ((3 : ℕ) * (3 : ℕ))) ^ 2 = 9 := by
    rw [Real.sq_sqrt (by positivity)]; norm_num
  have hrhs : (Real.sqrt ((2 : ℕ) * (1 : ℕ)) + Real.sqrt ((1 : ℕ) * (2 : ℕ))) ^ 2 = 8 := by
    have h2 : Real.sqrt ((2 : ℕ) * (1 : ℕ)) = Real.sqrt 2 := by norm_num
    have h2' : Real.sqrt ((1 : ℕ) * (2 : ℕ)) = Real.sqrt 2 := by norm_num
    rw [h2, h2']
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  linarith

/-- The 4-corner Hamming / `L¹` square `{0, 1}²` with Hamming distance (Section 1.1 of the preprint). -/
@[ext]
structure HammingSquare where
  fst : Fin 2
  snd : Fin 2
deriving DecidableEq

/-- Hamming distance on the 4-corner square `{0, 1}²`. -/
def hammingDist (p q : HammingSquare) : ℝ :=
  (if p.fst = q.fst then 0 else 1) + (if p.snd = q.snd then 0 else 1)

instance : MetricSpace HammingSquare where
  dist := hammingDist
  dist_self p := by simp [hammingDist]
  dist_comm p q := by
    simp only [hammingDist, eq_comm]
  dist_triangle p q r := by
    rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩; rcases r with ⟨r₁, r₂⟩
    fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
      fin_cases r₁ <;> fin_cases r₂ <;> norm_num [hammingDist]
  eq_of_dist_eq_zero := by
    intro p q h
    rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
    fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
      simp [hammingDist] at h ⊢

/-- **Hamming square obstruction** (Section 1.1 of the preprint):
the `L¹`/Hamming metric on the 4 corners of a square violates the four-point inequality
(`2² + 2² = 8 > 4 = 1² + 1² + 1² + 1²`). -/
theorem hammingSquare_not_fourPoint : ¬ FourPointInequality HammingSquare := by
  intro h
  have h4 := h ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩ ⟨0, 1⟩
  have hAC : dist (⟨0, 0⟩ : HammingSquare) ⟨1, 1⟩ = 2 := by
    change hammingDist _ _ = 2; norm_num [hammingDist]
  have hBD : dist (⟨1, 0⟩ : HammingSquare) ⟨0, 1⟩ = 2 := by
    change hammingDist _ _ = 2; norm_num [hammingDist]
  have hAB : dist (⟨0, 0⟩ : HammingSquare) ⟨1, 0⟩ = 1 := by
    change hammingDist _ _ = 1; norm_num [hammingDist]
  have hBC : dist (⟨1, 0⟩ : HammingSquare) ⟨1, 1⟩ = 1 := by
    change hammingDist _ _ = 1; norm_num [hammingDist]
  have hCD : dist (⟨1, 1⟩ : HammingSquare) ⟨0, 1⟩ = 1 := by
    change hammingDist _ _ = 1; norm_num [hammingDist]
  have hDA : dist (⟨0, 1⟩ : HammingSquare) ⟨0, 0⟩ = 1 := by
    change hammingDist _ _ = 1; norm_num [hammingDist]
  rw [hAC, hBD, hAB, hBC, hCD, hDA] at h4
  norm_num at h4

/-- Consequently, the Hamming square is not CAT(0) (and cannot embed in any geodesic
spectral space with its `L¹` distances). -/
theorem hammingSquare_not_isCAT0 : ¬ IsCAT0 HammingSquare :=
  fun h => hammingSquare_not_fourPoint h.fourPointInequality

end Obstructions

end TensorSpectrum
