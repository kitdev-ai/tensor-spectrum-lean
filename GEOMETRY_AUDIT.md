# Geometry Audit: *Euclidean Geometry in the Asymptotic Spectrum of Tensors*

This document audits the exact source of geometric structure in Part I of OpenAI (Nov 24, 2026), *Euclidean geometry in the asymptotic spectrum of tensors*, and maps every mathematical hypothesis directly onto its Lean 4 formalization in this repository (`TensorSpectrum/MultiParty.lean`, `TensorSpectrum/GaussianMeanWidth.lean`, and `TensorSpectrum/Geometry.lean`).

---

## 1. Executive Verdict: Is Euclidean Structure Derived from Tensor Laws, or Supplied by `K`?

**Both happen in different theorems — and keeping the base field `k` separate from the target placement space `K` makes the boundary completely sharp:**

1. **Metric, Euclidean-norm, CAT(0) curvature, and mean-width rigidity ARE genuinely derived from pure multilinear tensor laws over an arbitrary field `k` (with NO inner product or Hilbert space on the tensors):**
   - Tensor restriction ($S \le T$), direct sum ($\oplus$), Kronecker product ($\boxtimes$), and Strassen spectral points $F$ require **only `[CommSemiring k]` or `[Field k]`** — not $\mathbb{C}$, not an inner product, not characteristic $0$ (everything works over $\mathbb{F}_2$).
   - **Wire pseudometric, shared-label scaling, and Lipschitz relocation** (§2.2) follow purely from local tensor contractions (`wire_le_wire_kron_wire`, `place_update_le_place_kron_wire`) over any field `k`.
   - **Geodesics and joint convexity** (§3: Thm 3.1, Prop 3.3, Cor 3.4) follow from Strassen's Positivstellensatz (Hahn–Banach/Zorn) and the integral exterior-algebra anticommutation relation $D_j L_i + L_i D_j = \delta_{ij} I$ over $\mathbb{Z}$.
   - **Quadratic / Euclidean norm rigidity (Lemma 4.2) and CAT(0) nonpositive curvature (Theorem 4.3)** emerge without presupposing any inner product: the **$L^2$ exponent $\sqrt{t^2 + u^2}$ is injected algebraically** by the integral shifted free-fermion crossing identity (Theorem 4.1 / Appendix A), whose 1D chiral fermionic state-counting asymptotics satisfy $\log_2 D(H) \sim c\sqrt{H}$. This alone forces the parallelogram law on any realized normed plane and the Alexandrov/Bruhat–Tits midpoint inequality on any complete geodesic spectral space, ruling out non-Euclidean metrics such as the $L^1$/Hamming square.
   - **Gaussian mean-width rigidity (Theorem 5.3)** is derived on any Euclidean spectral flat $\mathbb{R}^d$ from joint convexity, Laurent-parameter degeneration / intersecting submodularity (Prop 5.2), Behrend 3-AP-free sets, and Schneider-style density of triangle support functions.
   - **Existence of finite-dimensional Euclidean flats $\mathbb{R}^d$ (Theorem 1.2)** is proved over every field `k` (via contradiction over prime fields $\mathbb{F}_p$ in §§7–16), assuming no external Hilbert space.

2. **In Theorem 1.1 (Theorem 6.1), the real Hilbert space `K` IS externally supplied as the target placement arena — and its inner product IS explicitly used:**
   - Crucially, `K` is **not** a quantum state Hilbert space $\bigotimes_j \mathcal{H}_j$. Tensors live in $\bigotimes_j k^{d_j}$ over an arbitrary field `k` with **no** inner product, unitarity, or complex structure.
   - `K` is the **externally prescribed geometric space** (`[NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]`) into which tensor leg indices $x : \mathrm{Fin}\,r \to K$ are placed.
   - Section 6 (`hilbert.tex`, Proof of Theorem 6.1) explicitly invokes `K`'s inner-product structure to:
     1. pick orthonormal coordinates on finite-dimensional subspaces $E \subset K$,
     2. characterize congruent placements via Gram matrices ($y_i = Q x_i + v$ for orthogonal $Q \in O(E)$),
     3. form random Gaussian linear maps $A = G/\sqrt{N} : E \to \mathbb{R}^N$ and take their **polar factors** $J = A(A^*A)^{-1/2}$ (explicitly requiring the Hilbert adjoint $A^*$),
     4. compose $J$ with the **orthogonal projection** $K \to E$ to obtain a contraction $B : K \to \mathbb{R}^N$,
     5. apply Gaussian variance concentration ($\operatorname{Var} f(G) = O(N^{-1})$) and extract a **Tychonoff-compactness subnet** (Axiom of Choice) pulling back the finite flats $\mathbb{R}^N$ from Theorem 1.2 onto `K`.
   - Theorem 1.1 proves **existence, not uniqueness**: while shared-label diagonals are uniquely pinned to $H(\Delta_S(q)) = W(S)\log_2 q$, prices $H(T; x)$ for general non-diagonal tensors $T$ are non-unique and non-constructive (relying heavily on Choice via ultralimits, Hahn–Banach/Zorn, and Tychonoff compactness).
   - Theorem 1.1/1.2 do **not** select a preferred dimension or unique space: *every* $\mathbb{R}^d$ and *every* real Hilbert space $K$ embeds in the spectrum.

---

## 2. Explicit Lean Type-Class Signature Audit

In our Lean formalization, the separation between algebraic tensor data and external metric/Hilbert geometry is enforced directly by the type classes on each declaration:

| Declaration | File | Algebraic hypotheses (tensors) | Geometric hypotheses (sites/arena) | Extra non-constructive axioms |
|---|---|---|---|---|
| `MTensor.wire_le_wire_kron_wire`, `MTensor.place_update_le_place_kron_wire` | `MultiParty.lean` | `[CommSemiring k]` | `[Fintype J] [DecidableEq J]` (pure finite set) | None |
| `MSpectralPoint.wireDist_triangle`, `logPrice_diagTensor`, `abs_logPrice_place_sub_le` | `MultiParty.lean` | `[CommSemiring k]` / `[Field k]` | `[Fintype J] [DecidableEq J]` (no metric assumed!) | Classical choice (via `Real`) |
| `MSpectralPoint.ofCut`, `diagPrice_ofCut`, `wireDist_ofCut` | `MultiParty.lean` | `[Field k]` | `[Fintype J] [DecidableEq J]` | Classical choice |
| `gaussianMeanWidth_pair`, `gaussianMeanWidth_triangle`, `gaussianMeanWidth_real` | `GaussianMeanWidth.lean` | *None* (pure Euclidean probability) | `[InnerProductSpace ℝ E] [FiniteDimensional ℝ E]` | Classical choice |
| `gaussianMeanWidthHilbert_pair`, `gaussianMeanWidthHilbert_triangle` | `GaussianMeanWidth.lean` | *None* | `[InnerProductSpace ℝ K]` (arbitrary dim) | Classical choice |
| `SpectralSpace k X` | `Geometry.lean` | `[Field k]` | `[MetricSpace X]` | Classical choice |
| `EuclideanSpectralFlat k d` | `Geometry.lean` | `[Field k]` | `EuclideanSpace ℝ (Fin d)` | Classical choice |
| `twoPointSpectralSpace`, `_isCongruenceInvariant` | `Geometry.lean` | `[Field k]` | `[MetricSpace X] [DecidableEq X]` (any metric space!) | Classical choice |
| `twoPointSpectralSpace_hilbert_diag` | `Geometry.lean` | `[Field k]` | `[InnerProductSpace ℝ K] [DecidableEq K]` | Classical choice |
| `geomMean_cut_not_additive` | `Geometry.lean` | `[Field k]` | `Fin 3` (pure 3-site set) | None beyond `Real.sqrt` |
| `hammingSquare_not_fourPoint`, `hammingSquare_not_isCAT0` | `Geometry.lean` | *None* | `HammingSquare` (`MetricSpace`) | None |
| `IsCAT0.fourPointInequality` | `Geometry.lean` | *None* | `[MetricSpace X]` | None |
| `innerProductSpace_parallelogram`, `innerProductSpace_isCAT0` | `Geometry.lean` | *None* | `[InnerProductSpace ℝ K]` | None |
| `Theorem_4_3_Curvature k X` *(statement)* | `Geometry.lean` | `[Field k]` | `[MetricSpace X] [CompleteSpace X]` + `IsGeodesicSpace X` | — |
| `Lemma_4_2_NormRigidity k V` *(statement)* | `Geometry.lean` | `[Field k]` | `[NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]` | — |
| `Theorem_5_3_MeanWidthRigidity k d` *(statement)* | `Geometry.lean` | `[Field k]` | `EuclideanSpace ℝ (Fin d)` | — |
| `Theorem_1_2_ExistenceOfSpectralFlats k` *(statement)* | `Geometry.lean` | `[Field k]` | `∀ d > 0, EuclideanSpace ℝ (Fin d)` | — |
| `Theorem_1_1_EuclideanPrices k K` *(statement)* | `Geometry.lean` | `[Field k]` | `[NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]` | — |

Notice how transparent this makes the audit:
- `Theorem_4_3_Curvature` assumes **no inner product anywhere** (only `[Field k]` and `[MetricSpace X] [CompleteSpace X]`, plus `IsGeodesicSpace X` and `Nonempty (SpectralSpace k X)`) and derives `IsCAT0 X`.
- `Lemma_4_2_NormRigidity` assumes **only a finite-dimensional real normed space `V`** (no `[InnerProductSpace ℝ V]`) and derives `SatisfiesParallelogramLaw V` (which by Jordan–von Neumann characterizes inner-product norms).
- `Theorem_1_1_EuclideanPrices` explicitly takes `[InnerProductSpace ℝ K] [CompleteSpace K]` as **input hypotheses** on `K` alongside `[Field k]` on `k`.

---

## 3. Section-by-Section Hypothesis & Mechanism Audit

| Preprint Result | What carries the geometry? | Algebraic / analytic engine | Choice / non-constructivity? |
|---|---|---|---|
| **§2.2 Wire pseudometric, diagonal scaling, Eq. (2) relocation** | **Pure tensor laws** (local contractions `wire_le_wire_kron_wire`, `place_update_le_place_kron_wire` + spectral monotonicity/multiplicativity) | Elementary multilinear algebra over any `CommSemiring k` | None for identities; spectral point `F` given |
| **§2.2 Lemma 2.1 (Zariski closure)** | Algebraic degeneration | Laurent-parameter limit + restriction monotonicity | None beyond spectral point `F` |
| **§2.4 Lemmas 2.2–2.3 (Strassen comparison & base change)** | Algebraic preorder duality | Localization of tensor semiring + convex cone separation / extreme states | **Yes** (Hahn–Banach / Zorn / well-ordering) |
| **§3.1 Theorem 3.1 (Exact extension & star-center minimax)** | **Pure tensor laws** $\to$ metric midpoints/splits | Strassen Positivstellensatz applied to weighted wire inequalities | **Yes** (extends $F$ via Choice / compactness) |
| **§3.2–3.3 Prop 3.3 & Cor 3.4 (Joint convexity & geodesic completion)** | **Pure tensor laws** $\to$ Busemann-convex uniquely geodesic spaces | Exterior-algebra anticommutation $D_j L_i + L_i D_j = \delta_{ij} I$ over $\mathbb{Z}$ (works in char 2!) + binary-splitting difference recursion | **Yes** (iterated completion / ultrafilters) |
| **§4.1 Theorem 4.1 & App. A (Shifted crossing identity)** | **The sole algebraic source of $L^2$/Euclidean quadratic scaling!** | Chiral free-fermion vertex superalgebra over $\mathbb{Z}$ + Cauchy–Binet unimodularity of Pascal minors; 1D Fermi–Dirac state count $\log_2 D(H) \sim c\sqrt{H}$ produces $\sqrt{t^2 + u^2 \pm \delta}$ | **No** (explicit integral algebraic identity over $\mathbb{Z}$!) |
| **§4.2 Lemma 4.2 (Norm rigidity)** | **Derived from Thm 4.1** (no inner product assumed on $V$) | Dual norm directional derivatives + shifted crossing exponents $\sqrt{t^2+u^2\pm\delta}$ force the parallelogram law | Indirect via Thm 3.1 / spectral point |
| **§4.3 Theorem 4.3 (CAT(0) curvature)** | **Derived from Lemma 4.2 + Cor 3.4** | Alexandrov/Reshetnyak pointed ultralimit blowups produce flat normed sectors that must be Euclidean $\implies$ squared midpoint inequality | **Yes** (pointed ultralimits / ultrafilters) |
| **§5.1–5.2 Prop 5.2 & Thm 5.3 (Mean-width rigidity)** | **Derived on any Euclidean flat $\mathbb{R}^d$** | Laurent degeneration $\to$ intersecting submodularity; Behrend 3-AP-free set $\to$ triangle half-perimeter upper bound; joint convexity + Minkowski cancellation + Gaussian/Riesz density of triangle support functions (Lemma 5.4) | Uses standard functional analysis (Riesz / Hahn–Banach) |
| **§6 Theorem 6.1 / Theorem 1.1 (Hilbert space prices)** | **Externally supplied `[InnerProductSpace ℝ K]`** + Thm 1.2 flats $\mathbb{R}^N$ | Orthonormal coordinates on $E \subset K$, random Gaussian $A = G/\sqrt{N}$, polar factor $J = A(A^*A)^{-1/2}$, orthogonal projection $K \to E$, $O(N^{-1})$ variance concentration, Tychonoff subnet | **Yes** (Tychonoff compactness / subnets on product space) |
| **§§7–16 Theorem 1.2 (Existence of $\mathbb{R}^d$ flats for all $d$)** | **Derived over every field `k`** (contradiction assuming maximal flat dim) | Mod-$p$ reduction to prime field $\mathbb{F}_p$, CAT(0) cube exclusion, catalyst wire routing, Mendel–Naor bounded-degree CAT(0) port graphs, $2^{-T}$ wire compression, Ryan Williams–style RAM diagonalization | **Yes** (ultralimits, Choice) |

---

## 4. Why Elementary Constructions Stop at Two Points (Proved Obstructions)

Our formalization proves both the maximal elementary positive case and two sharp obstructions from Section 1.1 of the preprint:

1. **Positive realization on 2 points (`twoPointSpectralSpace`, `twoPointSpectralSpace_isCongruenceInvariant`, `twoPointSpectralSpace_hilbert_diag`):**
   - For any field `k` and any two distinct points $u \neq v$ in any metric space `X` (and in particular any real Hilbert space `K`), scaling the unique nontrivial bipartite cut rank `MSpectralPoint.ofCut {pu}` by `dist u v` (= `‖u - v‖`) yields a complete, compatible, congruence-invariant spectral space on `{u, v}` whose binary wire costs `‖u - v‖` and whose shared `q`-valued label diagonal costs `gaussianMeanWidthHilbert (image x) * log₂ q`.
   - Congruence invariance when swapping $u \leftrightarrow v$ reduces directly to matrix transpose rank invariance (`MTensor.cutRank_compl` via `Matrix.rank_transpose`).

2. **Obstruction to cut averaging on 3 collinear points (`geomMean_cut_not_additive`):**
   - Even in dimension $d = 1$ with 3 collinear sites $\{0, 1, 2\} \subset \mathbb{R}$, the naive geometric mean $g(T) = \sqrt{\operatorname{rank}_{A_1}(T)\cdot\operatorname{rank}_{A_2}(T)}$ of the two adjacent cut ranks $A_1 = \{0\}$ and $A_2 = \{0,1\}$ gets wire prices right, **but fails $\oplus$-additivity** on $U = E_{01}(2)$ and $V = E_{12}(2)$:
     $$g(U \oplus V) = \sqrt{3 \cdot 3} = 3 \neq 2\sqrt{2} = \sqrt{2 \cdot 1} + \sqrt{1 \cdot 2} = g(U) + g(V).$$
   - Proved at the tensor level over every field `k` in `Geometry.lean`. This demonstrates why even a 3-point 1D flat genuinely requires Strassen's Positivstellensatz / geodesic extension (Theorem 3.1).

3. **Obstruction to $L^1$/Hamming geometry (`hammingSquare_not_fourPoint`, `hammingSquare_not_isCAT0`):**
   - On the 4 corners of the Hamming square $\{0,1\}^2$ with $L^1$ metric, diagonals have length $2$ and edges have length $1$, violating the four-point inequality: $2^2 + 2^2 = 8 > 4 = 1^2 + 1^2 + 1^2 + 1^2$.
   - Combined with our proved `IsCAT0.fourPointInequality`, this proves `¬ IsCAT0 HammingSquare` (whereas `innerProductSpace_isCAT0` proves every real inner product space is CAT(0)).

---

## 5. Formalization Status: Proved vs. Remaining

### Proved in This Repository (Zero `sorry`, Zero Custom `axiom`, Zero `native_decide`)

- **Layer 1 (Strassen's asymptotic spectrum of 3-tensors):**
  - `Tensor3`, restriction preorder, `⊕ₜ`, `⊠ₜ`, `⟨r⟩ₜ`, monotonicity, unit-tensor semiring equivalences, asymptotic restriction/rank/subrank, `SpectralPoint K` with weak topology, `subrank_le_spectralPoint_le_rank`, all three flattening ranks as spectral points (`flattenSpectralPoint₁/₂/₃`), matrix multiplication tensor `⟨a,b,c⟩ₘ` with $2 \le \omega \le 3$, and Strassen's support functionals.
- **Layer 2 (`MultiParty.lean`, `GaussianMeanWidth.lean`, `Geometry.lean`):**
  - Arbitrary finite multi-party tensors `MTensor k J`, restriction preorder, `⊕ₘ`, `⊠ₘ`, `tpow`, `diagTensor` ($\Delta_S(q)$), `fullDiag`, `wire` ($E_{ab}(q)$), `place`, `placeInFinset`, `reindexSites`, and Layer 1 $\leftrightarrow$ Layer 2 bridge.
  - Wire contraction (`wire_le_wire_kron_wire`), single-leg wire relocation (`place_update_le_place_kron_wire`), full-diagonal placement equivalence (`place_fullDiag_equiv_diagTensor`).
  - Multi-party spectral points `MSpectralPoint k J`, `comapEquiv`, bipartite cut spectral points `MSpectralPoint.ofCut` and `MTensor.cutRank_compl`.
  - **Wire pseudometric** (`wireDist_self`, `wireDist_nonneg`, `wireDist_symm`, `wireDist_triangle`), **diameter lower bound** (`wireDist_le_diagPrice`), **shared-label scaling law** (`logPrice_diagTensor`, `SpectralSpace.diag_scaling`), **single-site zero** (`logPrice_place_const`), and **Equation (2) Lipschitz relocation inequality** (`abs_logPrice_place_sub_le`, `SpectralSpace.relocation_bound`).
  - **Gaussian mean width** `gaussianMeanWidth` (on any finite-dimensional real inner product space, via Mathlib's `ProbabilityTheory.stdGaussian`) and `gaussianMeanWidthHilbert` (on any real Hilbert space `K`, via finite-dimensional span), with proved invariance, monotonicity, homogeneity, translation invariance, exact 2-point formula $W(\{u,v\}) = \|u-v\|$ (`gaussianMeanWidth_pair`), exact triangle half-perimeter formula $W(\{a,b,c\}) = \tfrac{1}{2}(\|a-b\|+\|b-c\|+\|c-a\|)$ (`gaussianMeanWidth_triangle`), and exact 1D interval-length formula (`gaussianMeanWidth_real`).
  - **Seminorm algebra** (`IsCongruenceInvariant.isIsometryInvariant`, `.isTranslationInvariant`, `.isReflectionInvariant`, `subadditive_of_convex_homog`, `abs_homogeneous_of_homog_refl`).
  - **CAT(0) & Hilbert geometry** (`IsCAT0.fourPointInequality`, `innerProductSpace_parallelogram`, `innerProductSpace_isCAT0`).
  - **Explicit 2-point Euclidean/Hilbert realization** (`twoPointSpectralSpace`, `twoPointSpectralSpace_isCongruenceInvariant`, `twoPointSpectralSpace_hilbert_diag`).
  - **Section 1.1 obstructions** (`geomMean_cut_not_additive`, `hammingSquare_not_fourPoint`, `hammingSquare_not_isCAT0`).
  - **Explicit `Prop` statements of all 5 main Part I/II/III theorems** (`Theorem_1_1_EuclideanPrices`, `Theorem_1_2_ExistenceOfSpectralFlats`, `Theorem_4_3_Curvature`, `Lemma_4_2_NormRigidity`, `Theorem_5_3_MeanWidthRigidity`).

### Remaining Unproved (Stated Explicitly as `Prop` Definitions)

Proving the five deep theorems from the 86-page preprint requires substantial additional libraries not yet in this repository:
1. **Strassen's Positivstellensatz & exact extension (Lemma 2.2, Theorem 3.1):** convex-cone separation on the localized tensor semiring + Hahn–Banach/Zorn extreme-point selection.
2. **Exterior-algebra interpolation & geodesic completion (Prop 3.3, Cor 3.4):** anticommutation on $\bigwedge^b k^Q$ + binary-splitting coupling induction.
3. **Shifted free-fermion crossing identity (Theorem 4.1, Appendix A) $\implies$ `Lemma_4_2_NormRigidity` & `Theorem_4_3_Curvature`:** normal-ordered free-fermion fields over $\mathbb{Z}$, Pascal-minor unimodularity, 1D Fermi–Dirac asymptotics, and pointed ultralimit blowups.
4. **`Theorem_5_3_MeanWidthRigidity`:** Laurent-parameter degeneration (Lemma 2.1, Prop 5.2), Behrend 3-AP-free triangle bound, and density of triangle support functions on $S^{d-1}$ (Lemma 5.4).
5. **`Theorem_1_2_ExistenceOfSpectralFlats` (Parts II–III, §§7–16):** prime-field transfer, CAT(0) cube exclusion, catalyst routing, Mendel–Naor bounded-degree CAT(0) port graphs, iterated wire compression, and RAM diagonalization.
6. **`Theorem_1_1_EuclideanPrices` (Section 6, Theorem 6.1):** given `Theorem_1_2_ExistenceOfSpectralFlats` + `Theorem_5_3_MeanWidthRigidity`, Gaussian concentration on random $N \times m$ matrices, polar factorization convergence $J = A(A^*A)^{-1/2}$, and Tychonoff compactness over the directed system of finite comparison families. *(Note: per OpenAI's own `lean/docs/379.md`, this infinite-dimensional Hilbert-space extension in Section 6 remains unformalized in `github.com/openai/math` as well.)*
