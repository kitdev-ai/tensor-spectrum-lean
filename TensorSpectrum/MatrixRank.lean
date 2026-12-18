module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Matrix Rank Lemmas for Direct Sums and Kronecker Products

This file proves the matrix-rank identities needed for the flattening-rank spectral points:
- `rank_fromCols_zero`: appending zero columns does not change `Matrix.rank`.
- `rank_fromBlocks_zero₁₂_zero₂₁`: the rank of a block-diagonal matrix `fromBlocks A 0 0 B`
  is `A.rank + B.rank`.
- `finrank_range_tensorProduct_map`: over a field, `finrank (range (f ⊗ g)) = finrank (range f) * finrank (range g)`.
- `rank_kronecker`: over a field, `(A ⊗ₖ B).rank = A.rank * B.rank`.
-/

@[expose] public section

open scoped Matrix Kronecker TensorProduct

namespace TensorSpectrum

section DirectSumRank

variable {K : Type*} [Field K]
variable {m m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Appending zero columns does not change the rank of a matrix. -/
theorem rank_fromCols_zero (A : Matrix m n₁ K) :
    (Matrix.fromCols A (0 : Matrix m n₂ K)).rank = A.rank := by
  suffices h :
      LinearMap.range (Matrix.fromCols A (0 : Matrix m n₂ K)).mulVecLin =
        LinearMap.range A.mulVecLin by
    rw [Matrix.rank, Matrix.rank, h]
  ext w
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v ∘ Sum.inl, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.fromCols]
  · rintro ⟨u, rfl⟩
    refine ⟨Sum.elim u 0, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.fromCols]

/-- The rank of a block-diagonal matrix `fromBlocks A 0 0 B` is the sum of the ranks of `A` and `B`. -/
theorem rank_fromBlocks_zero₁₂_zero₂₁ [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₂ n₂ K) :
    (Matrix.fromBlocks A (0 : Matrix m₁ n₂ K) (0 : Matrix m₂ n₁ K) B).rank =
      A.rank + B.rank := by
  let em : (m₁ ⊕ m₂ → K) ≃ₗ[K] (m₁ → K) × (m₂ → K) :=
    LinearEquiv.sumArrowLequivProdArrow m₁ m₂ K K
  let en : (n₁ ⊕ n₂ → K) ≃ₗ[K] (n₁ → K) × (n₂ → K) :=
    LinearEquiv.sumArrowLequivProdArrow n₁ n₂ K K
  have hcomp :
      em.toLinearMap.comp
          (Matrix.fromBlocks A (0 : Matrix m₁ n₂ K) (0 : Matrix m₂ n₁ K) B).mulVecLin =
        (A.mulVecLin.prodMap B.mulVecLin).comp en.toLinearMap := by
    ext v i <;>
      simp [em, en, LinearEquiv.sumArrowLequivProdArrow, Matrix.mulVec, dotProduct,
        Matrix.fromBlocks]
  have hrange :
      Submodule.map em.toLinearMap
          (LinearMap.range
            (Matrix.fromBlocks A (0 : Matrix m₁ n₂ K) (0 : Matrix m₂ n₁ K) B).mulVecLin) =
        (LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin) := by
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _ en.range,
      LinearMap.range_prodMap]
  have heq1 :
      (Matrix.fromBlocks A (0 : Matrix m₁ n₂ K) (0 : Matrix m₂ n₁ K) B).rank =
        Module.finrank K
          ((LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin)) := by
    rw [Matrix.rank, ← hrange, LinearEquiv.finrank_map_eq]
  rw [heq1]
  let eprod :
      ((LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin)) ≃ₗ[K]
        (LinearMap.range A.mulVecLin) × (LinearMap.range B.mulVecLin) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eprod.finrank_eq, Module.finrank_prod, Matrix.rank, Matrix.rank]

end DirectSumRank

section KroneckerRank

variable {K : Type*} [Field K]

/-- Over a field, the tensor product of two injective linear maps is injective. -/
theorem tensorProduct_map_injective
    {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup W₁] [AddCommGroup W₂]
    [Module K V₁] [Module K V₂] [Module K W₁] [Module K W₂]
    {f : V₁ →ₗ[K] W₁} {g : V₂ →ₗ[K] W₂}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨lf, hlf⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨lg, hlg⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  have hcomp : (TensorProduct.map lf lg).comp (TensorProduct.map f g) = LinearMap.id := by
    rw [← TensorProduct.map_comp, hlf, hlg, TensorProduct.map_id]
  exact Function.LeftInverse.injective (fun x => by
    have := LinearMap.congr_fun hcomp x
    simpa using this)

/-- Over a field, the rank of `TensorProduct.map f g` is the product of the ranks of `f` and `g`. -/
theorem finrank_range_tensorProduct_map
    {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup W₁] [AddCommGroup W₂]
    [Module K V₁] [Module K V₂] [Module K W₁] [Module K W₂]
    [Module.Finite K W₁] [Module.Finite K W₂]
    (f : V₁ →ₗ[K] W₁) (g : V₂ →ₗ[K] W₂) :
    Module.finrank K (LinearMap.range (TensorProduct.map f g)) =
      Module.finrank K (LinearMap.range f) * Module.finrank K (LinearMap.range g) := by
  have hfac :
      TensorProduct.map f g =
        (TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype).comp
          (TensorProduct.map f.rangeRestrict g.rangeRestrict) := by
    rw [← TensorProduct.map_comp]
    rfl
  have hsurj :
      Function.Surjective (TensorProduct.map f.rangeRestrict g.rangeRestrict) :=
    TensorProduct.map_surjective f.surjective_rangeRestrict g.surjective_rangeRestrict
  have hinj :
      Function.Injective
        (TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype) :=
    tensorProduct_map_injective (Submodule.injective_subtype _) (Submodule.injective_subtype _)
  rw [hfac, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj),
    LinearMap.finrank_range_of_inj hinj, Module.finrank_tensorProduct]

/-- Over a field, the rank of a Kronecker product of matrices is the product of their ranks. -/
theorem rank_kronecker
    {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₂ n₂ K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm₁ := Pi.basisFun K m₁
  let bn₁ := Pi.basisFun K n₁
  let bm₂ := Pi.basisFun K m₂
  let bn₂ := Pi.basisFun K n₂
  rw [Matrix.rank_eq_finrank_range_toLin (A ⊗ₖ B) (bm₁.tensorProduct bm₂) (bn₁.tensorProduct bn₂),
    Matrix.toLin_kronecker bn₁ bn₂ bm₁ bm₂ A B,
    finrank_range_tensorProduct_map,
    ← Matrix.rank_eq_finrank_range_toLin A bm₁ bn₁,
    ← Matrix.rank_eq_finrank_range_toLin B bm₂ bn₂]

end KroneckerRank

end TensorSpectrum
