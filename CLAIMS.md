# Scope of the Lean results

The table follows Section 17 of [the article](publication/matroid-compatibility.pdf). Every name below has the prefix `MatroidCompatibility.`. The [edition 1 JSON array](publication/certxiv-v1-claims.json) gives the full names, explicit assumptions, quotation text and logical dependencies.

## Hypotheses and limits

- **Sections 1 and 2.** The block and pairing results use linear maps between vector spaces. A coefficient subspace and a left span represent the subset choices. The incidence count uses a finite field and finite indexing and enumeration types. The exponent in Lean is the dimension of a solution subspace. The paper derives the tensor expression, specifies the loop condition for injectivity and interprets the calculations on represented flats.
- **Sections 3 and 4.** The reference and every candidate satisfy the common local rank bounds, the mixed rank identity and elementary inequalities for the pairing ranks. Both recover ranks as maxima of the same score against their own bases. Candidate pairing ranks on the tested levels are evaluations on independently supplied traces. The Lean proof derives the basis reduction and the intersection criterion. The paper checks the hypotheses for represented matroids. In particular it uses the cardinality of set intersection as the score. The general counting bound assumes finite trace sets and a joint witness.
- **Sections 5 and 6.** The allocation theorem assumes each link occurs on both sides. It concerns assigned points before taking projective orbits. The diagonal lower bound assumes an exact rectangle cover. Other Lean lemmas bound the elementary counts. The geometric normalization, extremal example and complete sharp theorem are on paper.
- **Sections 9a to 15.** The gap statements assume real endpoint functions with attained separate extrema and attained minimum difference. The last statement assumes each extremum forces a target class and that the targets do not occur together. The lattice definitions, existence of metric witnesses and information argument are on paper.

The proofs concerning modular flats, rigidity, classification of line patterns and diagonal weights are also on paper. The local [verification record](checks/RESULTS.md) reports kernel replay and axiom use. The count of generated Lean declarations is distinct from the number of mapped claims.

## Mapped declarations

| Key | Exact passage in Section 17 | Lean declaration after the common prefix |
| --- | --- | --- |
| mixed-rank | The mixed dimension is the sum of the left dimension, the lower image dimension and the quotient rank in (1). | `Block.rank_formula` |
| block | One upper block realizes a whole mixed dimension table exactly when one map on the lower kernel realizes its prescribed excesses. | `Block.exists_block_iff` |
| transport | Invertible linear changes of both ambient spaces and the coefficient space preserve the mixed dimension when the subspaces and maps are transported. | `Block.rank_invariant` |
| factor | Every linear map factors through a space of its rank by a surjection followed by an injection, and the dual of the surjection is injective. | `Pairing.exists_factor` |
| pairing | For a factored kernel map, the quotient rank plus both trace dimensions equals the boundary dimension plus the pairing rank. | `Pairing.quotientRank_eq` |
| coefficients | On a finite partially ordered set, every integer function is the sum over lower intervals of a unique coefficient function. | `Exposure.coefficients_exist_unique` |
| exposure | For finite linear data, the count of maps satisfying all inverse image tests equals the weighted sum in (4) with exponents given by the solution space dimensions. | `Exposure.exposure_count` |
| levels | Equality of all ranks is equivalent to agreement on perfect pairings at the interior equal levels. | `Bases.rank_iff` |
| certificates | A pair admits all the required ranks exactly when both sides accept a common coloring. | `Combined.rank_factorization_iff` |
| free | Free combination is equivalent to intersection of every nonempty retained left profile with every nonempty retained right profile. | `Combined.free_combination_iff` |
| count | For finite levels and finite left trace spaces with a joint witness, the number of colorings satisfies the product bound of Theorem A. | `Boundary.certificate_bound` |
| links | When each link occurs on both sides, exact point coincidences are equivalent to distinct link positions and disjoint allocations for unmatched points away from the links. | `Plane.allocations_iff` |
| diagonal | Every rectangle cover of a finite diagonal needs at least as many rectangles as diagonal entries. | `Plane.diagonal_lower_bound` |
| gaps | The gaps agree exactly when one index attains both separate extrema. | `Gaps.equality_iff` |
| pointwise | The joint gap is positive exactly when each index admits its own strict price. | `Gaps.pointwise_price` |
| common | The separate gap is positive exactly when a common strict price exists. | `Gaps.common_price` |
| shifts | The two positivity tests agree after every common real shift of the gaps exactly when the gaps are equal. | `Gaps.all_shifts` |
| missing | If each extremum forces a prescribed class and those classes never occur together, the joint gap is strictly larger. | `Gaps.missing_pair` |
