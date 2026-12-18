# TensorSpectrum — Strassen's Asymptotic Spectrum & Euclidean Tensor Geometry in Lean 4

A Lean 4 + Mathlib formalization of Strassen's asymptotic spectrum of tensors:
- **Layer 1:** 3-tensor foundations, restriction preorder, asymptotic rank/subrank, flattening-rank spectral points, compact weak topology of the spectrum, matrix multiplication tensors (`2 ≤ ω ≤ 3`), and Strassen's support functionals.
- **Layer 2:** Arbitrary multi-party tensors, placed tensors, spectral spaces, wire pseudometric, shared-label scaling, Lipschitz relocation, Gaussian mean width, CAT(0) & Hilbert geometry, explicit 2-point Euclidean/Hilbert realization, Section 1.1 obstructions, and explicit Lean statements + hypothesis audit ([`GEOMETRY_AUDIT.md`](GEOMETRY_AUDIT.md)) of Part I of OpenAI (Nov 24, 2026), *Euclidean geometry in the asymptotic spectrum of tensors*.

Zero `sorry`, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only), zero `native_decide`.

## Build Instructions

```bash
# requires elan; the toolchain is pinned in lean-toolchain
lake exe cache get
lake build
```

All Lean files use the Lean 4.36 module system (`module` / `public import` / `@[expose] public section`) with targeted Mathlib imports so builds remain lightweight.

## Design Decisions

### Coordinate Bundled Representation (`Tensor3 K`) vs. Abstract `TensorProduct`

We represent a 3-tensor over a commutative semiring (primarily a field `K`, such as `ℂ` or an arbitrary field `k`) as a bundled coordinate structure:

```lean
structure Tensor3 (K : Type*) where
  dim₁ : ℕ
  dim₂ : ℕ
  dim₃ : ℕ
  entry : Fin dim₁ → Fin dim₂ → Fin dim₃ → K
```

We chose this representation over bundling arbitrary finite-dimensional vector spaces `V₁, V₂, V₃` with `t : V₁ ⊗[K] V₂ ⊗[K] V₃` for four reasons:

1. **Universe stability:** `Tensor3 K` resides in the same universe as `K` (rather than `Type (u + 1)`), avoiding universe-lifting friction when forming `SpectralPoint K ⊆ (Tensor3 K → ℝ)`, its product topology, and Tychonoff compactness.
2. **Dimension-polymorphic restriction without casts:** Because `(T.act A B C).dimᵢ` equals the target matrix dimensions definitionally (`@[reducible]`), the restriction relation `S ≤ T` (`∃ A B C, T.act A B C = S`) compares tensors of arbitrary sizes cleanly without `HEq` or `Fin.cast` transport.
3. **Direct reuse of Mathlib's matrix API:** Flattening matrices (`flatten₁`, `flatten₂`, `flatten₃`), linear-map actions (`flatten₁ (T.act A B C) = A * flatten₁ T * (B ⊗ₖ C)ᵀ`), block-diagonal direct sums (`Matrix.fromBlocks`), and Kronecker products (`Matrix.kronecker`, `Matrix.toLin_kronecker`, `TensorProduct.toMatrix_map`) plug straight into `Mathlib.LinearAlgebra.Matrix.Rank` and `Mathlib.LinearAlgebra.Matrix.Kronecker`.
4. **Quotient preordered semiring:** Quotienting `Tensor3 K` by mutual restriction (`≅ₜ`) yields `TensorQuot K` equipped with both `CommSemiring` and `PartialOrder` instances, directly matching Strassen's preordered semiring formalism.

### Dual Asymptotic Restriction Definitions

We formalize both standard formulations of asymptotic restriction and prove their exact relationship:
- `AsympRestrict` (`S ≲ₜ T`, `T ≳ₜ S`): `∃ e = o(n), ∀ n, S^{⊠n} ≤ ⟨2^{e(n)}⟩ₜ ⊠ₜ T^{⊠n}` (Strassen 1988; Wigderson–Zuiddam 2022) — the semiring asymptotic preorder needed for Strassen's duality theorem.
- `AsympRestrictPow`: `∃ e = o(n), ∀ n, S^{⊠n} ≤ T^{⊠(n + e(n))}` — the extra-copy formulation.

We prove `AsympRestrictPow S T → S ≲ₜ T` unconditionally, and prove the converse whenever `∃ k, ⟨2⟩ₜ ≤ T^{⊠k}`.

## Module Map and Main Definitions & Theorems

| File | Contents |
|---|---|
| [`TensorSpectrum/Basic.lean`](TensorSpectrum/Basic.lean) | `Tensor3 K`, `act`, `act_one`, `act_act`, `Preorder (Tensor3 K)` (restriction `≤`), restriction equivalence `ResEquiv` (`≅ₜ`), `directSum` (`⊕ₜ`), `kron` (`⊠ₜ`), `unitTensor` (`⟨r⟩ₜ`), `tpow`, `cycle`, `swap₁₂`, `unitTensor_add` (`⟨r⟩ₜ ⊕ₜ ⟨s⟩ₜ = ⟨r+s⟩ₜ`), `unitTensor_mul` (`⟨r⟩ₜ ⊠ₜ ⟨s⟩ₜ = ⟨rs⟩ₜ`), `directSum_mono`, `kron_mono`, `tpow_mono`, all semiring laws up to `≅ₜ`, and `TensorQuot K` (`CommSemiring` + `PartialOrder`). |
| [`TensorSpectrum/MatrixRank.lean`](TensorSpectrum/MatrixRank.lean) | Reusable field-level matrix rank theorems: `rank_fromCols_zero`, `rank_fromBlocks_zero₁₂_zero₂₁`, `tensorProduct_map_injective`, `finrank_range_tensorProduct_map`, and `rank_kronecker` (`(A ⊗ₖ B).rank = A.rank * B.rank`). |
| [`TensorSpectrum/Flattening.lean`](TensorSpectrum/Flattening.lean) | `flatten₁`, `flatten₂`, `flatten₃`, `flattenRank₁`, `flattenRank₂`, `flattenRank₃`; `flatten₁_act`; monotonicity, additivity, multiplicativity, and unit-tensor normalization for all three modes (modes 2 & 3 via `cycle`); `unitTensor_le_unitTensor_iff` (`⟨r⟩ₜ ≤ ⟨s⟩ₜ ↔ r ≤ s`); `le_unitTensor_one_of_flattenRanks_le_one`. |
| [`TensorSpectrum/Rank.lean`](TensorSpectrum/Rank.lean) | `tensorRank` (`R`), `subrank` (`Q`), `asympRank` (`R̃`), `asympSubrank` (`Q̃`); Fekete convergence `tendsto_asympRank` and `tendsto_asympSubrank` (via `Submultiplicative.tendsto_lim`); `AsympRestrict` (`≲ₜ`) and `AsympRestrictPow` (preorder, monotonicity, equivalence under `⟨2⟩ₜ ≤ T^{⊠k}`); full characterizations `asympRestrict_unitTensor_iff`, `asympRestrictPow_unitTensor_iff`, `unitTensor_asympRestrictPow_iff`. |
| [`TensorSpectrum/Spectrum.lean`](TensorSpectrum/Spectrum.lean) | `SpectralPoint K` (`AsympSpectrum K`), `FunLike`, `map_zero`, `nonneg`, `map_unitTensor`, `map_tpow`, `sandwich_bounds` (`Q(T) ≤ Q̃(T) ≤ φ(T) ≤ R̃(T) ≤ R(T)`), `mono_asymp`, `comapCycle`; **Layer 1 main result**: `flattenSpectralPoint₁`, `flattenSpectralPoint₂`, `flattenSpectralPoint₃ : SpectralPoint K`; weak topology (`TopologicalSpace`, `T2Space`, `CompactSpace`), `spectralPointSet K`, `isClosed_spectralPointSet`, `isCompact_spectralPointSet`. |
| [`TensorSpectrum/MatMul.lean`](TensorSpectrum/MatMul.lean) | Matrix multiplication tensor `matMulTensor a b c` (`⟨a, b, c⟩ₘ`), `matMulTensor_cycle`, `matMulTensor_kron`, `matMulTensor_tpow`, exact flattening ranks (`flattenRank₁_matMulTensor`, `flattenRankᵢ_matMulTensor_sq = n²`), naive upper bound `tensorRank_matMulTensor_le`, exponent `omega K` with `two_le_omega` (`2 ≤ ω(K)`) and `omega_le_three` (`ω(K) ≤ 3`), and pairwise distinctness `flattenSpectralPoint₁_ne_two`, `flattenSpectralPoint₂_ne_three`, `flattenSpectralPoint₁_ne_three`. |
| [`TensorSpectrum/SupportFunctional.lean`](TensorSpectrum/SupportFunctional.lean) | `support`, `IsOblique`, `IsTight`, `IsTight.isOblique`, `isTight_unitTensor`, `isTight_matMulTensor`, `Simplex3`, `SupportDist`, marginals, `shannonEntropy` (`shannonEntropy_nonneg`, `shannonEntropy_le_logb_card`, `shannonEntropy_uniform`), `basisSupportFunctional` (`basisSupportFunctional_unitTensor : ρ_θ(⟨r⟩ₜ) = r`), `lowerSupportFunctional` (`ζ_θ`), `upperSupportFunctional` (`ζ^θ`). |
| [`TensorSpectrum/MultiParty.lean`](TensorSpectrum/MultiParty.lean) | **Layer 2 multi-party algebra:** `MTensor k J`, restriction preorder `≤`, `⊕ₘ`, `⊠ₘ`, `tpow`, shared-label diagonals `diagTensor` (`Δ_S(q)`), `fullDiag`, wires `wire` (`E_{ab}(q)`), `place`, `placeInFinset`; local contractions `wire_le_wire_kron_wire`, `place_update_le_place_kron_wire`; `MSpectralPoint k J`, bipartite cut spectral points `MSpectralPoint.ofCut`; **proved**: wire pseudometric (`wireDist_triangle`), diameter lower bound (`wireDist_le_diagPrice`), shared-label scaling (`logPrice_diagTensor`), single-site zero (`logPrice_place_const`), Equation (2) Lipschitz relocation (`abs_logPrice_place_sub_le`), and Layer 1 $\leftrightarrow$ Layer 2 bridge. |
| [`TensorSpectrum/GaussianMeanWidth.lean`](TensorSpectrum/GaussianMeanWidth.lean) | **Layer 2 Gaussian mean width:** `gaussianMeanWidth` (finite-dimensional real inner product space, via Mathlib's `ProbabilityTheory.stdGaussian`) and `gaussianMeanWidthHilbert` (arbitrary real Hilbert space `K`); **proved**: `sqrt_two_pi_mul_integral_abs_inner_stdGaussian`, monotonicity, nonnegativity, translation/scaling/isometry invariance, exact 2-point formula `gaussianMeanWidth_pair` (`W({u,v}) = ‖u - v‖`), exact triangle half-perimeter formula `gaussianMeanWidth_triangle` (`W({a,b,c}) = (‖a-b‖+‖b-c‖+‖c-a‖)/2`), exact 1D formula `gaussianMeanWidth_real`, and Hilbert-space lifts. |
| [`TensorSpectrum/Geometry.lean`](TensorSpectrum/Geometry.lean) | **Layer 2 spectral spaces & geometry:** `SpectralSpace k X`, `EuclideanSpectralFlat k d`, `IsCongruenceInvariant`, `IsIsometryInvariant`, `IsJointlyConvex`, `IsPosHomogeneous`, `IsGeodesicSpace`, `IsCAT0`, `FourPointInequality`, `SatisfiesParallelogramLaw`; **proved**: `SpectralSpace.nonneg`, `diag_scaling`, `relocation_bound`, seminorm algebra (`subadditive_of_convex_homog`, `abs_homogeneous_of_homog_refl`), `IsCAT0.fourPointInequality`, `innerProductSpace_parallelogram`, `innerProductSpace_isCAT0`, explicit 2-point realization (`twoPointSpectralSpace`, `_isCongruenceInvariant`, `_hilbert_diag`), and Section 1.1 obstructions (`geomMean_cut_not_additive`, `hammingSquare_not_fourPoint`, `hammingSquare_not_isCAT0`); **explicit `Prop` statements**: `Theorem_1_1_EuclideanPrices`, `Theorem_1_2_ExistenceOfSpectralFlats`, `Theorem_4_3_Curvature`, `Lemma_4_2_NormRigidity`, `Theorem_5_3_MeanWidthRigidity`. |
| [`GEOMETRY_AUDIT.md`](GEOMETRY_AUDIT.md) | Detailed hypothesis audit separating what Euclidean/CAT(0) geometry emerges from pure multilinear algebra over any field `k` vs. what is externally supplied by the real Hilbert space `K` in Theorem 1.1. |

## Axiom Verification

```lean
-- Layer 1
#print axioms TensorSpectrum.SpectralPoint.flattenSpectralPoint₁
#print axioms TensorSpectrum.SpectralPoint.flattenSpectralPoint₂
#print axioms TensorSpectrum.SpectralPoint.flattenSpectralPoint₃
#print axioms TensorSpectrum.SpectralPoint.instCompactSpace
#print axioms TensorSpectrum.Tensor3.flattenRank₁_matMulTensor_sq
#print axioms TensorSpectrum.Tensor3.two_le_omega
#print axioms TensorSpectrum.Tensor3.omega_le_three

-- Layer 2
#print axioms TensorSpectrum.MSpectralPoint.wireDist_triangle
#print axioms TensorSpectrum.MSpectralPoint.logPrice_diagTensor
#print axioms TensorSpectrum.MSpectralPoint.abs_logPrice_place_sub_le
#print axioms TensorSpectrum.gaussianMeanWidth_pair
#print axioms TensorSpectrum.gaussianMeanWidth_triangle
#print axioms TensorSpectrum.gaussianMeanWidth_real
#print axioms TensorSpectrum.twoPointSpectralSpace
#print axioms TensorSpectrum.twoPointSpectralSpace_isCongruenceInvariant
#print axioms TensorSpectrum.twoPointSpectralSpace_hilbert_diag
#print axioms TensorSpectrum.geomMean_cut_not_additive
#print axioms TensorSpectrum.hammingSquare_not_fourPoint
#print axioms TensorSpectrum.IsCAT0.fourPointInequality
#print axioms TensorSpectrum.innerProductSpace_isCAT0
```

All report solely `[propext, Classical.choice, Quot.sound]`.

## Sources

- V. Strassen, *The asymptotic spectrum of tensors*, J. reine angew. Math. **384** (1988), 102–152.
- V. Strassen, *Degeneration and complexity of bilinear maps: some asymptotic spectra*, J. reine angew. Math. **413** (1991), 127–180.
- M. Christandl, P. Vrana, J. Zuiddam, *Universal points in the asymptotic spectrum of tensors*, J. Amer. Math. Soc. **36** (2023), 31–79 (arXiv:1709.07851, 2018).
- A. Wigderson, J. Zuiddam, *Asymptotic spectra: theory, applications and extensions* (survey, 2022).
- OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (preprint, November 24, 2026).

## Licence

Apache-2.0 (see `LICENSE`). Depends on [Physlib](https://github.com/leanprover-community/physlib)
(Apache-2.0) and Mathlib (Apache-2.0). The preprint audited here is
*Euclidean geometry in the asymptotic spectrum of tensors* (OpenAI, 24 Nov 2026,
github.com/openai/math); its theorems 1.1, 1.2, 4.3, 5.3 and Lemma 4.2 are stated here, not proved.
