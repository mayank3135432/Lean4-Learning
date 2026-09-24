/-
# Real Analysis from scratch — root module

Everything is built without Mathlib, on top of Lean's core `Nat`, `Int` and `List`:

* `Basic/Sets`, `Basic/Finsets`          — sets and finite sets
* `Algebra/OrderedField`                 — our own ordered-field class and its algebra
* `Algebra/RingNorm`, `Algebra/Tactics`  — verified `oring` / `olinarith` tactics
* `Numbers/Rat`                          — ℚ as a quotient of fractions
* `Numbers/Real`                         — ℝ as Cauchy sequences of rationals
* `Numbers/Archimedean`                  — Archimedean property, density of ℚ
* `Numbers/Completeness`                 — least-upper-bound property, `sSup`/`sInf`
* `Cardinality`                          — countability, Cantor, ℝ uncountable
* `Analysis/Sequences`                   — limits, MCT, Bolzano–Weierstrass, Cauchy
* `Analysis/Topology`                    — open/closed sets, compactness, Heine–Borel
* `Analysis/FunctionalLimits`            — limits of functions
* `Analysis/Continuity`                  — continuity, IVT, EVT, uniform continuity
* `Analysis/Differentiation`             — derivatives, Rolle, MVT
* `Analysis/Taylor`                      — Taylor's theorem (Lagrange remainder)
* `Analysis/Integration`                 — Riemann integral, FTC
-/
import LeanProjects.Real_Analysis.Basic.Sets
import LeanProjects.Real_Analysis.Basic.Finsets
import LeanProjects.Real_Analysis.Algebra.OrderedField
import LeanProjects.Real_Analysis.Algebra.RingNorm
import LeanProjects.Real_Analysis.Algebra.Tactics
import LeanProjects.Real_Analysis.Numbers.Rat
import LeanProjects.Real_Analysis.Numbers.Real
import LeanProjects.Real_Analysis.Numbers.Archimedean
import LeanProjects.Real_Analysis.Numbers.Completeness
import LeanProjects.Real_Analysis.Cardinality
import LeanProjects.Real_Analysis.Analysis.Sequences
import LeanProjects.Real_Analysis.Analysis.Topology
import LeanProjects.Real_Analysis.Analysis.FunctionalLimits
import LeanProjects.Real_Analysis.Analysis.Continuity
import LeanProjects.Real_Analysis.Analysis.Differentiation
import LeanProjects.Real_Analysis.Analysis.Taylor
import LeanProjects.Real_Analysis.Analysis.Integration
