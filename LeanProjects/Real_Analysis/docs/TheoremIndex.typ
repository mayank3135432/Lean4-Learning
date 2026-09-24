// Theorem index for the Real_Analysis formalization.
#set document(title: "Real Analysis from Scratch — Theorem Index")
#set page(paper: "a4", margin: (x: 1.8cm, y: 2cm), numbering: "1", flipped: false)
#set text(font: "New Computer Modern", size: 9.5pt)
#show raw: set text(font: ("DejaVu Sans Mono", "Noto Sans Math", "STIX Two Math"), size: 8.3pt)
#show heading.where(level: 1): set text(size: 12pt)

#align(center)[
  #text(size: 17pt, weight: "bold")[Real Analysis from Scratch — Theorem Index]
  #v(0.2em)
  #text(size: 10pt, style: "italic")[Where each textbook result lives in `LeanProjects/Real_Analysis`
  (all names in namespace `RealAnalysis`). See `RealAnalysis.typ` for explanations.]
]
#v(0.6em)

= Sets and finite sets

#table(
  columns: (1.25fr, 1fr, auto),
  stroke: 0.4pt + luma(205),
  inset: 4.5pt,
  fill: (_, y) => if y == 0 { luma(235) },
  [*Result*], [*Lean name*], [*File*],
  [Sets as predicates `α → Prop`], [`Set`], [`Basic/Sets.lean`],
  [Extensionality of sets], [`Set.ext`], [`Basic/Sets.lean`],
  [De Morgan: `(s ∪ t)ᶜ = sᶜ ∩ tᶜ`], [`Set.compl_union`], [`Basic/Sets.lean`],
  [De Morgan for indexed unions], [`Set.compl_iUnion`], [`Basic/Sets.lean`],
  [`image f s ⊆ t ↔ s ⊆ preimage f t`], [`Set.image_subset_iff`], [`Basic/Sets.lean`],
  [Finite subsets], [`Finset`], [`Basic/Finsets.lean`],
  [Cardinality is independent of the enumeration], [`Finset.card_eq`], [`Basic/Finsets.lean`],
  [`|insert a s| = |s| + 1` for `a ∉ s`], [`Finset.card_insert_of_not_mem`], [`Basic/Finsets.lean`],
  [`s ⊆ t → |s| ≤ |t|`], [`Finset.card_le_of_subset`], [`Basic/Finsets.lean`],
  [`|s ∪ t| ≤ |s| + |t|`], [`Finset.card_union_le`], [`Basic/Finsets.lean`],
  [Injective images preserve cardinality], [`Finset.card_image_of_injOn`], [`Basic/Finsets.lean`],
  [Induction on finsets], [`Finset.induction_on`], [`Basic/Finsets.lean`],
  [Pigeonhole principle (finsets)], [`Finset.exists_ne_map_eq_of_card_lt`], [`Basic/Finsets.lean`],
)

= Ordered fields and tactics

#table(
  columns: (1.25fr, 1fr, auto),
  stroke: 0.4pt + luma(205),
  inset: 4.5pt,
  fill: (_, y) => if y == 0 { luma(235) },
  [*Result*], [*Lean name*], [*File*],
  [Our ordered-field axioms], [`OrderedField`], [`Algebra/OrderedField.lean`],
  [Triangle inequality], [`abs_add`], [`Algebra/OrderedField.lean`],
  [`|a - c| ≤ |a - b| + |b - c|`], [`abs_sub_le`], [`Algebra/OrderedField.lean`],
  [Reverse triangle inequality], [`abs_abs_sub_abs_le`], [`Algebra/OrderedField.lean`],
  [Bernoulli's inequality], [`one_add_mul_le_pow`], [`Algebra/OrderedField.lean`],
  [Telescoping sums], [`sumRange_telescope`], [`Algebra/OrderedField.lean`],
  [Soundness of the normaliser], [`Tac.norm_sound`], [`Algebra/RingNorm.lean`],
  [Soundness of `oring`], [`Tac.RExpr.eq_of_norm_eq`], [`Algebra/RingNorm.lean`],
  [Certificate check for `olinarith`], [`Tac.lin_contra_le`], [`Algebra/RingNorm.lean`],
)

= Rational numbers

#table(
  columns: (1.25fr, 1fr, auto),
  stroke: 0.4pt + luma(205),
  inset: 4.5pt,
  fill: (_, y) => if y == 0 { luma(235) },
  [*Result*], [*Lean name*], [*File*],
  [Fractions with positive denominator], [`Frac`], [`Numbers/Rat.lean`],
  [ℚ as a quotient], [`Rat`], [`Numbers/Rat.lean`],
  [Inverse is well defined], [`Frac.inv_respects`], [`Numbers/Rat.lean`],
  [Archimedean property of ℚ], [`Rat.exists_nat_gt`], [`Numbers/Rat.lean`],
)

= Real numbers

#table(
  columns: (1.25fr, 1fr, auto),
  stroke: 0.4pt + luma(205),
  inset: 4.5pt,
  fill: (_, y) => if y == 0 { luma(235) },
  [*Result*], [*Lean name*], [*File*],
  [Cauchy sequences of rationals], [`CauSeq`], [`Numbers/Real.lean`],
  [Cauchy sequences are bounded], [`CauSeq.bounded`], [`Numbers/Real.lean`],
  [Non-null sequences are bounded away from 0], [`CauSeq.away_from_zero`], [`Numbers/Real.lean`],
  [Trichotomy for Cauchy sequences], [`CauSeq.trichotomy`], [`Numbers/Real.lean`],
  [ℝ as a quotient of Cauchy sequences], [`Real`], [`Numbers/Real.lean`],
  [ℝ is an ordered field], [`Real.orderedField`], [`Numbers/Real.lean`],
  [`ofRat p < ofRat q ↔ p < q`], [`Real.ofRat_lt`], [`Numbers/Real.lean`],
  [A real is the limit of its rationals], [`Real.approx`], [`Numbers/Real.lean`],
  [Archimedean property of ℝ], [`Real.archimedean`], [`Numbers/Archimedean.lean`],
  [`1/(n+1) < ε` for some `n`], [`Real.exists_nat_one_div_lt`], [`Numbers/Archimedean.lean`],
  [Density of ℚ in ℝ], [`Real.exists_rat_between`], [`Numbers/Archimedean.lean`],
  [Least-upper-bound property], [`exists_lub`], [`Numbers/Completeness.lean`],
  [Greatest-lower-bound property], [`exists_glb`], [`Numbers/Completeness.lean`],
  [Approximation property of `sSup`], [`exists_gt_of_lt_sSup`], [`Numbers/Completeness.lean`],
)

= Cardinality

#table(
  columns: (1.25fr, 1fr, auto),
  stroke: 0.4pt + luma(205),
  inset: 4.5pt,
  fill: (_, y) => if y == 0 { luma(235) },
  [*Result*], [*Lean name*], [*File*],
  [Equinumerosity is an equivalence], [`Equinumerous.trans`], [`Cardinality.lean`],
  [Countable ⇔ image of ℕ], [`countable_iff_exists_surjective`], [`Cardinality.lean`],
  [Cantor pairing is injective], [`pair_injective`], [`Cardinality.lean`],
  [ℕ × ℕ is countable], [`countable_nat_prod`], [`Cardinality.lean`],
  [ℤ is countably infinite], [`countablyInfinite_int`], [`Cardinality.lean`],
  [ℚ is countable], [`countable_rat`], [`Cardinality.lean`],
  [Cantor's theorem], [`cantor`], [`Cardinality.lean`],
  [`|α| < |Set α|`], [`cardLE_set`], [`Cardinality.lean`],
  [No surjection ℕ → ℝ], [`not_surjective_nat_real`], [`Cardinality.lean`],
  [ℝ is uncountable], [`real_uncountable`], [`Cardinality.lean`],
  [Pigeonhole principle], [`pigeonhole`], [`Cardinality.lean`],
  [No injection `Fin (n+1) → Fin n`], [`no_injection_fin`], [`Cardinality.lean`],
  [ℕ is infinite], [`nat_infinite`], [`Cardinality.lean`],
)

= Sequences

#table(
  columns: (1.25fr, 1fr, auto),
  stroke: 0.4pt + luma(205),
  inset: 4.5pt,
  fill: (_, y) => if y == 0 { luma(235) },
  [*Result*], [*Lean name*], [*File*],
  [Uniqueness of limits], [`ConvergesTo.unique`], [`Analysis/Sequences.lean`],
  [Convergent ⇒ bounded], [`ConvergesTo.bounded`], [`Analysis/Sequences.lean`],
  [Limit of a sum], [`ConvergesTo.add`], [`Analysis/Sequences.lean`],
  [Limit of a product], [`ConvergesTo.mul`], [`Analysis/Sequences.lean`],
  [Limit of a quotient], [`ConvergesTo.div`], [`Analysis/Sequences.lean`],
  [Order limit theorem], [`ConvergesTo.le_of_le`], [`Analysis/Sequences.lean`],
  [Squeeze theorem], [`ConvergesTo.squeeze`], [`Analysis/Sequences.lean`],
  [`1/(n+1) → 0`], [`converges_one_div`], [`Analysis/Sequences.lean`],
  [Monotone Convergence Theorem], [`monotone_convergence`], [`Analysis/Sequences.lean`],
  [Subsequences of convergent sequences], [`ConvergesTo.subseq`], [`Analysis/Sequences.lean`],
  [Monotone subsequence lemma], [`exists_monotone_subseq`], [`Analysis/Sequences.lean`],
  [Bolzano–Weierstrass], [`bolzano_weierstrass`], [`Analysis/Sequences.lean`],
  [Cauchy criterion], [`cauchy_iff_convergent`], [`Analysis/Sequences.lean`],
)

= Topology

#table(
  columns: (1.25fr, 1fr, auto),
  stroke: 0.4pt + luma(205),
  inset: 4.5pt,
  fill: (_, y) => if y == 0 { luma(235) },
  [*Result*], [*Lean name*], [*File*],
  [Open, limit point, closed, interior, closure], [`IsOpen`], [`Analysis/Topology.lean`],
  [Unions of open sets are open], [`isOpen_iUnion`], [`Analysis/Topology.lean`],
  [Limit points via sequences], [`limitPoint_iff_seq`], [`Analysis/Topology.lean`],
  [Closed ⇔ complement open], [`isClosed_iff_isOpen_compl`], [`Analysis/Topology.lean`],
  [Closed sets contain their limits], [`IsClosed.mem_of_tendsto`], [`Analysis/Topology.lean`],
  [Interior is the largest open subset], [`subset_interior`], [`Analysis/Topology.lean`],
  [Closure is the smallest closed superset], [`closure_subset`], [`Analysis/Topology.lean`],
  [`(closure A)ᶜ = interior Aᶜ`], [`compl_closure`], [`Analysis/Topology.lean`],
  [Closure of ℚ is ℝ], [`closure_rat`], [`Analysis/Topology.lean`],
  [`[a, b]` is compact], [`Icc_isCompact`], [`Analysis/Topology.lean`],
  [Closed subsets of compact sets], [`IsCompact.of_isClosed_subset`], [`Analysis/Topology.lean`],
  [Heine–Borel], [`heine_borel`], [`Analysis/Topology.lean`],
  [Compact ⇔ sequentially compact], [`isCompact_iff_seqCompact`], [`Analysis/Topology.lean`],
)

= Limits and continuity

#table(
  columns: (1.25fr, 1fr, auto),
  stroke: 0.4pt + luma(205),
  inset: 4.5pt,
  fill: (_, y) => if y == 0 { luma(235) },
  [*Result*], [*Lean name*], [*File*],
  [Sequential criterion for functional limits], [`funLimit_iff_seq`], [`Analysis/FunctionalLimits.lean`],
  [Uniqueness of functional limits], [`FunLimit.unique`], [`Analysis/FunctionalLimits.lean`],
  [Divergence criterion], [`not_funLimit_of_seq`], [`Analysis/FunctionalLimits.lean`],
  [Sequential characterisation of continuity], [`continuousAt_iff_seq`], [`Analysis/Continuity.lean`],
  [Continuity ⇔ `lim f = f c`], [`continuousAt_iff_funLimit`], [`Analysis/Continuity.lean`],
  [Composition of continuous functions], [`ContinuousAt.comp`], [`Analysis/Continuity.lean`],
  [Continuous image of compact is compact], [`IsCompact.image`], [`Analysis/Continuity.lean`],
  [Extreme Value Theorem], [`extreme_value`], [`Analysis/Continuity.lean`],
  [Intermediate Value Theorem], [`intermediate_value`], [`Analysis/Continuity.lean`],
  [Continuous on compact ⇒ uniformly continuous], [`IsCompact.uniformlyContinuousOn`], [`Analysis/Continuity.lean`],
)

= Differentiation and Taylor

#table(
  columns: (1.25fr, 1fr, auto),
  stroke: 0.4pt + luma(205),
  inset: 4.5pt,
  fill: (_, y) => if y == 0 { luma(235) },
  [*Result*], [*Lean name*], [*File*],
  [Carathéodory's characterisation], [`hasDerivAt_iff`], [`Analysis/Differentiation.lean`],
  [Differentiable ⇒ continuous], [`HasDerivAt.continuousAt`], [`Analysis/Differentiation.lean`],
  [Product rule], [`HasDerivAt.mul`], [`Analysis/Differentiation.lean`],
  [Chain rule], [`HasDerivAt.comp`], [`Analysis/Differentiation.lean`],
  [Power rule], [`HasDerivAt.pow`], [`Analysis/Differentiation.lean`],
  [Interior extremum theorem], [`deriv_eq_zero_of_max`], [`Analysis/Differentiation.lean`],
  [Rolle's theorem], [`rolle`], [`Analysis/Differentiation.lean`],
  [Mean Value Theorem], [`mean_value`], [`Analysis/Differentiation.lean`],
  [Cauchy's generalised MVT], [`cauchy_mean_value`], [`Analysis/Differentiation.lean`],
  [`f' = 0` ⇒ constant], [`eq_of_deriv_zero`], [`Analysis/Differentiation.lean`],
  [`f' > 0` ⇒ strictly increasing], [`strictMono_of_deriv_pos`], [`Analysis/Differentiation.lean`],
  [Taylor's theorem (Lagrange remainder)], [`taylor`], [`Analysis/Taylor.lean`],
)

= Integration

#table(
  columns: (1.25fr, 1fr, auto),
  stroke: 0.4pt + luma(205),
  inset: 4.5pt,
  fill: (_, y) => if y == 0 { luma(235) },
  [*Result*], [*Lean name*], [*File*],
  [Partitions as sorted lists], [`IsPartition`], [`Analysis/Integration.lean`],
  [Sorted insertion commutes], [`ins_comm`], [`Analysis/Integration.lean`],
  [`L ≤ R ≤ U` for Riemann sums], [`lowerSum_le_riemannSum`], [`Analysis/Integration.lean`],
  [Refinement raises lower sums], [`lowerSum_le_ins`], [`Analysis/Integration.lean`],
  [`L(f, P) ≤ U(f, Q)`], [`lowerSum_le_upperSum'`], [`Analysis/Integration.lean`],
  [Lower integral ≤ upper integral], [`lowerIntegral_le_upperIntegral`], [`Analysis/Integration.lean`],
  [Riemann's integrability criterion], [`integrable_iff`], [`Analysis/Integration.lean`],
  [Bounds `m(b-a) ≤ ∫ ≤ M(b-a)`], [`integral_bounds`], [`Analysis/Integration.lean`],
  [Riemann sums approximate the integral], [`riemannSum_approx`], [`Analysis/Integration.lean`],
  [Continuous ⇒ integrable], [`integrable_of_continuous`], [`Analysis/Integration.lean`],
  [Riemann sums on uniform partitions converge], [`riemannSum_tendsto_integral`], [`Analysis/Integration.lean`],
  [Additivity over intervals], [`IntegrableOn.split`], [`Analysis/Integration.lean`],
  [Integrability on adjacent intervals], [`IntegrableOn.join`], [`Analysis/Integration.lean`],
  [FTC 1: `∫ₐᵇ F' = F b - F a`], [`ftc_evaluation`], [`Analysis/Integration.lean`],
  [FTC 2: `x ↦ ∫ₐˣ f` is continuous], [`ftc_continuous`], [`Analysis/Integration.lean`],
  [FTC 2: `(∫ₐˣ f)' = f`], [`ftc_derivative`], [`Analysis/Integration.lean`],
)
