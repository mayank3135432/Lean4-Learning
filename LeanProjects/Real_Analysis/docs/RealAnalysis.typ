// Real Analysis from Scratch in Lean 4 — an explanatory companion to the formalization
// in `LeanProjects/Real_Analysis`.  All Lean snippets are verbatim excerpts.

#set document(title: "Real Analysis from Scratch in Lean 4")
#set page(paper: "a4", margin: (x: 2.2cm, y: 2.3cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => { pagebreak(weak: true); v(0.4em); it; v(0.4em) }
#show heading: it => { v(0.5em); it; v(0.25em) }
#show raw: set text(font: ("DejaVu Sans Mono", "Noto Sans Math", "STIX Two Math"))
#show raw.where(block: true): it => block(
  fill: luma(247), stroke: 0.5pt + luma(215), inset: (x: 9pt, y: 7pt), radius: 3pt,
  width: 100%, breakable: true, text(size: 8.3pt, it))
#show raw.where(block: false): it => box(
  fill: luma(243), inset: (x: 2pt), outset: (y: 2pt), radius: 2pt, text(size: 9.2pt, it))
#show link: set text(fill: rgb("#1f4e8c"))

#let accent = rgb("#1f4e8c")
#let thm(kind, name, body) = block(
  width: 100%, inset: (left: 10pt, rest: 7pt), stroke: (left: 2pt + accent),
  fill: rgb("#f3f6fb"), breakable: true,
)[*#kind*#if name != none [ (#name)]. #body]
#let theorem(name, body) = thm("Theorem", name, body)
#let definition(name, body) = thm("Definition", name, body)
#let idea(body) = block(width: 100%, inset: 8pt, radius: 3pt, fill: rgb("#fbf7ee"),
  stroke: 0.5pt + rgb("#e4d6b2"))[*Proof idea.* #body]

#align(center)[
  #v(2.5cm)
  #text(size: 22pt, weight: "bold")[Real Analysis from Scratch]
  #v(0.2em)
  #text(size: 14pt)[A Lean 4 formalization without Mathlib]
  #v(1.2em)
  #text(size: 11pt, style: "italic")[
    Sets · Finite sets · ℚ · ℝ via Cauchy sequences · Archimedean property ·
    Density of ℚ · Cardinality · Topology of ℝ · Heine–Borel · Bolzano–Weierstrass ·
    Sequences · Monotone Convergence · Functional limits · Continuity · IVT · EVT ·
    Derivatives · Rolle · MVT · Taylor · Riemann integration · FTC
  ]
  #v(2cm)
]

#block(inset: (x: 1.2cm))[
  #set text(size: 10pt)
  *Abstract.* This document explains a from-scratch formalization of first-course real
  analysis in Lean 4, written *without Mathlib* and without Lean's built-in algebraic
  hierarchy. Starting from Lean's core `Nat`, `Int` and `List`, we define our own sets,
  finite sets, an `OrderedField` class, the rational numbers as a quotient of fractions,
  and the real numbers as equivalence classes of Cauchy sequences of rationals. We prove
  that ℝ is a complete ordered field, then develop the standard theory: the Archimedean
  property and the density of ℚ; countability and Cantor's theorem; limits of sequences,
  the Monotone Convergence Theorem and Bolzano–Weierstrass; open, closed and compact sets
  and the Heine–Borel theorem; functional limits and continuity with the Intermediate and
  Extreme Value Theorems; differentiation up to Rolle, the Mean Value Theorem and Taylor's
  theorem; and the Riemann integral with Riemann's integrability criterion and both halves
  of the Fundamental Theorem of Calculus. To keep proofs readable without Mathlib we also
  build two small *verified* tactics, `oring` (ring normalisation) and `olinarith`
  (linear arithmetic), by reflection. Every snippet below is quoted verbatim from the
  sources; the whole development compiles with no `sorry`, and its main theorems depend
  only on Lean's three standard axioms.
]

#v(1fr)
#outline(depth: 2, indent: auto)
#pagebreak()

= Overview

== Ground rules

The formalization lives in `LeanProjects/Real_Analysis/`. It imports nothing but Lean's
core library, and from that library it uses only:

- the data types `Nat`, `Int`, `List`, `Prod`, `Option`, `Fin`, quotients (`Quotient`) and
  classical logic (`Classical.choice`);
- notation type classes such as `Add`, `LE`, `OfNat`, `Membership`, `HasSubset`, so that we
  can write `a + b`, `x ≤ y`, `x ∈ S`, `2`;
- general-purpose tactics (`simp`, `omega`, `rcases`, …). `omega` and `grind` are only used
  on goals about `Nat` and `Int`, never on our own number systems.

Everything mathematical — sets, finite sets, ordered fields, ℚ, ℝ, limits, continuity,
derivatives, integrals — is defined in the project. There is *no* `sorry` anywhere, and
`#print axioms` on every main theorem reports only `propext`, `Classical.choice` and
`Quot.sound`.

== Module map

#table(
  columns: (auto, 1fr),
  stroke: 0.4pt + luma(200),
  inset: 5pt,
  [*Module*], [*Contents*],
  [`Basic/Sets`], [Sets as predicates, Boolean algebra, images, preimages, De Morgan],
  [`Basic/Finsets`], [Finite subsets, cardinality, finset induction, pigeonhole],
  [`Algebra/OrderedField`], [Our `OrderedField` class, ~300 algebra/order/`abs`/`max`/power/sum lemmas],
  [`Algebra/RingNorm`], [A verified polynomial normaliser with rational coefficients],
  [`Algebra/Tactics`], [The tactics `oring` and `olinarith` (reflection + Fourier–Motzkin)],
  [`Numbers/Rat`], [ℚ as a quotient of fractions; `OrderedField ℚ`; Archimedean property of ℚ],
  [`Numbers/Real`], [Cauchy sequences, ℝ as a quotient; `OrderedField ℝ`; approximation lemmas],
  [`Numbers/Archimedean`], [Archimedean property of ℝ, density of ℚ],
  [`Numbers/Completeness`], [Least-upper-bound property (bisection), `sSup`, `sInf`],
  [`Cardinality`], [Countable sets, ℕ×ℕ, ℤ, ℚ countable; Cantor; ℝ uncountable; pigeonhole],
  [`Analysis/Sequences`], [Limits, limit algebra, order limits, MCT, subsequences, BW, Cauchy criterion],
  [`Analysis/Topology`], [Open/closed sets, interior, closure, limit points, compactness, Heine–Borel],
  [`Analysis/FunctionalLimits`], [ε–δ limits of functions, sequential criterion, limit algebra],
  [`Analysis/Continuity`], [Continuity, compact images, EVT, IVT, uniform continuity],
  [`Analysis/Differentiation`], [Derivatives (Carathéodory), rules, Fermat, Rolle, MVT, Cauchy MVT],
  [`Analysis/Taylor`], [Taylor's theorem with Lagrange remainder],
  [`Analysis/Integration`], [Partitions, Darboux & Riemann sums, integrability, additivity, FTC],
)

The dependency order is linear: sets and the algebra layer first, then ℚ, then ℝ and its
completeness, then analysis. To build everything:

```sh
lake build LeanProjects.Real_Analysis.All
```

= Sets and finite sets

== Sets

A set of elements of `α` is simply a predicate on `α`. Membership, inclusion, union and so on
are provided through Lean's notation classes, so the usual symbols work.

```lean
/-- A set of elements of `α`, represented by its membership predicate. -/
def Set (α : Type) : Type := α → Prop
```

Set-builder notation `{x | p x}` is a small macro:

```lean
/-- Set-builder notation `{x | p x}` and `{x : α | p x}`. -/
syntax "{" ident " | " term "}" : term
syntax "{" ident " : " term " | " term "}" : term
macro_rules
  | `({ $x:ident | $p }) => `(Set.setOf fun $x => $p)
  | `({ $x:ident : $t | $p }) => `(Set.setOf fun ($x : $t) => $p)
```

The file proves the Boolean-algebra identities, image/preimage lemmas and De Morgan's laws,
including the indexed versions used later for open covers:

```lean
/-- De Morgan for indexed families. -/
theorem compl_iUnion (U : ι → Set α) : (iUnion U)ᶜ = iInter fun i => (U i)ᶜ :=
  ext fun _ => ⟨fun h i hi => h ⟨i, hi⟩, fun h ⟨i, hi⟩ => h i hi⟩
```

== Finite sets

A set is *finite* if some list enumerates it, and a `Finset α` is a set together with that
proof. Unlike raw lists, two finsets with the same elements are *equal* (by extensionality
of sets), which is the behaviour one expects mathematically.

```lean
/-- A set is finite if some list enumerates it. -/
def Set.Finite {α : Type} (s : Set α) : Prop := ∃ l : List α, ∀ x, x ∈ s ↔ x ∈ l
```

```lean
/-- Finite subsets of `α`. -/
def Finset (α : Type) : Type := {s : Set α // s.Finite}
```

The cardinality is the length of a duplicate-free enumeration. The key fact is that this
number does not depend on the enumeration chosen. It follows from the lemma "a duplicate-free
list contained in another list is no longer than it", proved by removing elements one at a
time:

```lean
/-- A duplicate-free list contained in another list is not longer than it. -/
theorem length_le_of_subset : ∀ {l₁ l₂ : List α}, NoDup l₁ → (∀ x, x ∈ l₁ → x ∈ l₂) →
    l₁.length ≤ l₂.length
  ⋯
```

```lean
/-- Cardinality: the length of a duplicate-free enumeration. -/
noncomputable def card (s : Finset α) : Nat := (Classical.choose s.exists_nodup).length
```

```lean
/-- The cardinality does not depend on the chosen enumeration. -/
theorem card_eq {s : Finset α} {l : List α} (hl : NoDup l) (h : ∀ x, x ∈ s ↔ x ∈ l) :
    card s = l.length := by
  ⋯
```

With `insert`, `∪`, `∩`, `filter`, `image` and `range n` in place, we prove the expected
cardinality laws. We also prove an induction principle (`Finset.induction_on`: prove `P ∅`
and show `P` survives inserting a new element) and the pigeonhole principle:

```lean
/-- **Pigeonhole principle.** If `f` maps `s` into `t` and `t` is smaller than `s`, then
two distinct elements of `s` have the same image. -/
theorem exists_ne_map_eq_of_card_lt {s : Finset α} {t : Finset β} (f : α → β)
    (hf : ∀ x, x ∈ s → f x ∈ t) (h : card t < card s) :
    ∃ x, x ∈ s ∧ ∃ y, y ∈ s ∧ x ≠ y ∧ f x = f y := by
  ⋯
```

Finsets reappear in the definition of compactness, where a *finite* subcover is a finset of
indices.

= An ordered-field toolkit

== Our own `OrderedField` class

Both ℚ and ℝ will be ordered fields, and a great deal of elementary algebra is common to
them: inequalities, absolute values, `max`, powers, finite sums. We state the axioms once,
as our own type class, and prove every consequence *generically*.

```lean
/-- An ordered field: a field with a total order compatible with `+` and `*`.
Division by zero is a junk value (`0⁻¹ = 0`). -/
class OrderedField (α : Type) extends Add α, Mul α, Neg α, Inv α, LE α, LT α where
  zero : α
  one : α
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)
  add_comm : ∀ a b : α, a + b = b + a
  add_zero : ∀ a : α, a + zero = a
  add_neg : ∀ a : α, a + -a = zero
  mul_assoc : ∀ a b c : α, a * b * c = a * (b * c)
  mul_comm : ∀ a b : α, a * b = b * a
  mul_one : ∀ a : α, a * one = a
  mul_add : ∀ a b c : α, a * (b + c) = a * b + a * c
  mul_inv : ∀ a : α, a ≠ zero → a * a⁻¹ = one
  inv_zero : zero⁻¹ = zero
  zero_ne_one : zero ≠ one
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : α, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : α, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : α, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ a b c : α, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : α, zero ≤ a → zero ≤ b → zero ≤ a * b
```

Subtraction, division, numerals and powers are *derived* from the axioms. For example
`a - b` is by definition `a + -b`, and the numeral `2` is `natCast 2 = 1 + 1`:

```lean
/-- The canonical map `ℕ → α`. -/
def natCast : Nat → α
  | 0 => zero
  | 1 => one
  | n + 2 => natCast (n + 1) + one
```

From these twenty axioms, `OrderedField.lean` derives about 300 lemmas. Examples are
cancellation, `neg_neg`, `mul_eq_zero`, `inv_inv`, the `≤`/`<` calculus (`add_lt_add`,
`mul_le_mul`, `lt_div_iff`, …), `zero_lt_one`, the absolute value (`abs_add`, the triangle
inequality `abs_sub_le`, `abs_mul`, `abs_lt`), `max`/`min`, powers (`pow_add`, Bernoulli's
inequality `one_add_mul_le_pow`), and finite sums `sumRange` (linearity, telescoping,
`abs_sumRange_le`). For instance:

```lean
theorem abs_sub_le (a b c : α) : |a - c| ≤ |a - b| + |b - c| := by
  have := abs_add (a - b) (b - c); rwa [sub_add_sub_cancel] at this
```

```lean
/-- Bernoulli's inequality. -/
theorem one_add_mul_le_pow {x : α} (hx : 0 ≤ x) (n : Nat) : 1 + n * x ≤ (1 + x) ^ n := by
  ⋯
```

== Two home-made, verified tactics

Without Mathlib there is no `ring` and no `linarith`. Doing every algebraic step by hand
would roughly triple the length of the analysis files, so we build small replacements. Both
work by *reflection*: a meta-program translates the goal into a syntax tree, a verified
function computes on the tree, and one soundness theorem turns the computation into a
proof. The kernel re-checks everything, so a bug in the meta-program can only make a tactic
*fail*, never prove something false.

*Reflection for `oring`.* Expressions are reified into the inductive type `RExpr`:

```lean
/-- Syntax trees of ordered-field expressions. -/
inductive RExpr where
  | atom (i : Nat)
  | num (n : Nat)
  | add (a b : RExpr)
  | mul (a b : RExpr)
  | sub (a b : RExpr)
  | neg (a : RExpr)
  | pow (a : RExpr) (n : Nat)
  | inv (n : Nat)
  | divNum (a : RExpr) (n : Nat)
```

`RExpr.norm` computes a canonical polynomial: a sorted list of monomials (exponent vectors)
with *rational* coefficients. The coefficients are a tiny rational type `QC` kept in lowest
terms, so that numeric denominators such as `ε/2 + ε/2 = ε` are handled. The soundness
theorem says that normalising does not change the value in *any* ordered field:

```lean
/-- **Soundness of `oring`.** -/
theorem RExpr.eq_of_norm_eq (xs : List α) (e₁ e₂ : RExpr) (h : e₁.norm = e₂.norm) :
    e₁.denote xs = e₂.denote xs := by
  rw [norm_sound, norm_sound, h]
```

So `oring` reifies both sides, checks `norm e₁ = norm e₂` by evaluation, and closes the goal
with `eq_of_norm_eq`. Anything that is not `+ - * ⁻¹ /` or a numeral power becomes an opaque
atom: `f x`, `|x|`, `(x - c)⁻¹`, and so on.

*Fourier–Motzkin for `olinarith`.* To prove `a ≤ b` it assumes `b < a` and looks for a
contradiction. Every hypothesis `x ≤ y`, `x < y`, `x = y`, `¬ x < y`, … over the same type
becomes `0 ≤ p` or `0 < p` with `p` normalised by `RExpr.norm`, and conjunctions are split.
Fourier–Motzkin elimination (over our rational coefficients) then searches for non-negative
multipliers `kᵢ` with `∑ kᵢ pᵢ` equal to a negative constant. Such a certificate is replayed
through the lemma

```lean
theorem lin_contra_le (xs : List α) (S : RExpr) (n d : Nat) (hS : 0 ≤ S.denote xs)
    (h : S.norm = (RExpr.neg (RExpr.divNum (RExpr.num n) d)).norm) (hn : 0 < n) (hd : 0 < d) :
    False := by
  ⋯
```

where the equation `S.norm = …` is again checked by evaluation. Typical uses read exactly
like the mathematics:

```lean
/-- If `|a| ≤ A`, `|d| ≤ D` and the differences are small, `a b` is close to `c d`. -/
theorem abs_mul_sub_mul_lt {a b c d A D ε : α} (hA : 0 < A) (hD : 0 < D)
    (ha : |a| ≤ A) (hd : |d| ≤ D) (h₁ : |b - d| < ε / 2 * A⁻¹) (h₂ : |a - c| < ε / 2 * D⁻¹) :
    |a * b - c * d| < ε := by
  have e : a * b - c * d = a * (b - d) + d * (a - c) := by oring
  rw [e]
  have k₁ : |a * (b - d)| < ε / 2 := by
    rw [abs_mul]
    calc |a| * |b - d| ≤ A * |b - d| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ < A * (ε / 2 * A⁻¹) := mul_lt_mul_of_pos_left h₁ hA
      _ = ε / 2 * (A * A⁻¹) := by oring
      _ = ε / 2 := by rw [mul_inv (ne_of_gt hA), mul_one]
  have k₂ : |d * (a - c)| < ε / 2 := by
    rw [abs_mul]
    calc |d| * |a - c| ≤ D * |a - c| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _ < D * (ε / 2 * D⁻¹) := mul_lt_mul_of_pos_left h₂ hD
      _ = ε / 2 * (D * D⁻¹) := by oring
      _ = ε / 2 := by rw [mul_inv (ne_of_gt hD), mul_one]
  have := lt_of_le_of_lt (abs_add _ _) (add_lt_add k₁ k₂)
  rwa [add_halves] at this
```

The same tactics work unchanged on ℚ and on ℝ, since they only need an `OrderedField`
instance.

= The rational numbers

A *fraction* is a pair of integers with positive denominator, and ℚ is the quotient by
cross-multiplication.

```lean
/-- A fraction `num / den` with positive denominator. -/
structure Frac where
  num : Int
  den : Int
  den_pos : 0 < den
```

```lean
/-- Cross-multiplication equivalence of fractions. -/
def Equiv (a b : Frac) : Prop := a.num * b.den = b.num * a.den
```

```lean
/-- The rational numbers. -/
def Rat : Type := Quotient Frac.setoid
```

Operations are defined on fractions and lifted through the quotient. Each lift needs a proof
that the operation respects equivalence; for addition this is an integer identity, which
core Lean's `grind` proves:

```lean
theorem add_respects {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') : add a b ≈ add a' b' := by
  rw [equiv_def] at *; simp only [add]; grind
```

```lean
protected def add : ℚ → ℚ → ℚ :=
  Quotient.lift₂ (fun a b => Quotient.mk Frac.setoid (Frac.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (Frac.add_respects ha hb))
protected def neg : ℚ → ℚ :=
  Quotient.lift (fun a => Quotient.mk Frac.setoid (Frac.neg a)) (fun _ _ ha => Quotient.sound (Frac.neg_respects ha))
protected def mul : ℚ → ℚ → ℚ :=
  Quotient.lift₂ (fun a b => Quotient.mk Frac.setoid (Frac.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (Frac.mul_respects ha hb))
protected def inv : ℚ → ℚ :=
  Quotient.lift (fun a => Quotient.mk Frac.setoid (Frac.inv a)) (fun _ _ ha => Quotient.sound (Frac.inv_respects ha))
protected def le : ℚ → ℚ → Prop :=
  Quotient.lift₂ Frac.le (fun _ _ _ _ ha hb =>
    propext ⟨Frac.le_respects ha hb, Frac.le_respects (Frac.equiv_symm ha) (Frac.equiv_symm hb)⟩)
protected def lt (a b : ℚ) : Prop := Rat.le a b ∧ ¬ Rat.le b a
```

The inverse is the delicate operation: it must pick a positive denominator, so it
case-splits on the sign of the numerator. Well-definedness then needs the fact that
equivalent fractions have numerators of the same sign. The order is `a.num * b.den ≤
b.num * a.den`, which is well defined because denominators are positive. Each field and
order axiom reduces to an integer identity or inequality on representatives, and together
they give the instance:

```lean
/-- **ℚ is an ordered field.** -/
instance : OrderedField ℚ where
  add := Rat.add
  mul := Rat.mul
  neg := Rat.neg
  inv := Rat.inv
  le := Rat.le
  lt := Rat.lt
  zero := Rat.zero
  one := Rat.one
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_add := mul_add
  mul_inv := mul_inv
  inv_zero := inv_zero
  zero_ne_one := zero_ne_one
  le_refl := le_refl
  le_trans := le_trans
  le_antisymm := le_antisymm
  le_total := le_total
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := add_le_add_left
  mul_nonneg := mul_nonneg
```

Finally, the *Archimedean property of ℚ*: `a/d < |a| + 1` because `d ≥ 1`.

```lean
/-- **Archimedean property of ℚ.** Every rational is below some natural number. -/
theorem exists_nat_gt (q : ℚ) : ∃ n : Nat, q < n := by
  ⋯
```

= The real numbers via Cauchy sequences

== Cauchy sequences and their equivalence

```lean
/-- A sequence of rationals is Cauchy. -/
def IsCauchy (f : Nat → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : Nat, ∀ m, N ≤ m → ∀ n, N ≤ n → |f m - f n| < ε
```

```lean
/-- Cauchy sequences of rationals. -/
structure CauSeq where
  seq : Nat → ℚ
  cauchy : IsCauchy seq
```

```lean
/-- Two Cauchy sequences are equivalent when their difference tends to `0`. -/
def Equiv (f g : CauSeq) : Prop :=
  ∀ ε : ℚ, 0 < ε → Eventually fun n => |f.seq n - g.seq n| < ε
```

Sums and products are taken pointwise. That they are again Cauchy uses boundedness of Cauchy
sequences (`CauSeq.bounded`) and the estimate `abs_mul_sub_mul_lt` shown above. The
*inverse* is the interesting case. A Cauchy sequence that does not tend to `0` is eventually
bounded away from `0`:

```lean
/-- A sequence not equivalent to `0` is eventually bounded away from `0`. -/
theorem away_from_zero {f : CauSeq} (h : ¬ Equiv f (const 0)) :
    ∃ δ : ℚ, 0 < δ ∧ Eventually fun n => δ ≤ |f.seq n| := by
  ⋯
```

so its pointwise inverse is Cauchy. The inverse of a null sequence is defined to be `0`,
using classical logic:

```lean
open Classical in
/-- Inverse: pointwise inverse, or `0` for sequences tending to `0`. -/
noncomputable def inv (f : CauSeq) : CauSeq :=
  if h : Equiv f (const 0) then const 0 else ⟨fun n => (f.seq n)⁻¹, inv_cauchy f h⟩
```

== Order: positivity and trichotomy

A Cauchy sequence is *positive* if it is eventually above some positive rational. The
crucial lemma is trichotomy, which follows from `away_from_zero` and the Cauchy property:

```lean
/-- A Cauchy sequence is positive if it is eventually above some positive rational. -/
def Pos (f : CauSeq) : Prop := ∃ δ : ℚ, 0 < δ ∧ Eventually fun n => δ ≤ f.seq n
```

```lean
/-- **Trichotomy** for Cauchy sequences. -/
theorem trichotomy (f : CauSeq) : Pos f ∨ Equiv f (const 0) ∨ Pos (neg f) := by
  ⋯
```

== The field ℝ

```lean
/-- The real numbers: Cauchy sequences of rationals up to equivalence. -/
def Real : Type := Quotient CauSeq.setoid
```

On ℝ we set `x < y ↔ Pos (y - x)` and `x ≤ y ↔ x < y ∨ x = y`. The algebraic axioms reduce to
the pointwise identities in ℚ (for example `add_assoc` is literally `RealAnalysis.add_assoc`
on each term). The order axioms reduce to facts about `Pos`: sums and products of positive
sequences are positive, `f` and `-f` are not both positive, and trichotomy. The result:

```lean
/-- **ℝ is an ordered field.** -/
noncomputable instance Real.orderedField : OrderedField ℝ where
  add := Real.add
  mul := Real.mul
  neg := Real.neg
  inv := Real.inv
  le := Real.le
  lt := Real.lt
  zero := Real.zero
  one := Real.one
  add_assoc := Real.add_assoc
  add_comm := Real.add_comm
  add_zero := Real.add_zero
  add_neg := Real.add_neg
  mul_assoc := Real.mul_assoc
  mul_comm := Real.mul_comm
  mul_one := Real.mul_one
  mul_add := Real.mul_add
  mul_inv := Real.mul_inv
  inv_zero := Real.inv_zero
  zero_ne_one := Real.zero_ne_one
  le_refl := Real.le_refl
  le_trans := Real.le_trans
  le_antisymm := Real.le_antisymm
  le_total := Real.le_total
  lt_iff_le_not_le := Real.lt_iff_le_not_le
  add_le_add_left := Real.add_le_add_left
  mul_nonneg := Real.mul_nonneg
```

From here on ℝ is used *only* through the `OrderedField` interface, plus a handful of
bridging lemmas. The most important one says that a real number is the limit of the
rationals that define it:

```lean
/-- **Approximation.** A real number is the limit of its defining rational sequence:
eventually `|x - f n| ≤ ε`. -/
theorem approx (f : CauSeq) {ε : ℚ} (hε : 0 < ε) :
    Eventually fun n => |ofCauSeq f - ofRat (f.seq n)| ≤ ofRat ε := by
  ⋯
```

Together with `ofRat_lt : ofRat p < ofRat q ↔ p < q` this gives: every real lies below some
rational (`exists_rat_gt`), and every positive real lies above some positive rational
(`exists_pos_rat_lt`).

= The Archimedean property and the density of ℚ

#theorem("Archimedean property")[For every real `x` there is a natural number `n > x`.]

The proof goes through a rational `q > x`, and then the Archimedean property of ℚ:

```lean
/-- **Archimedean property.** The natural numbers are unbounded in `ℝ`. -/
theorem archimedean (x : ℝ) : ∃ n : Nat, x < n := by
  obtain ⟨q, hq⟩ := exists_rat_gt x
  obtain ⟨n, hn⟩ := Rat.exists_nat_gt q
  refine ⟨n, lt_trans hq ?_⟩
  rw [← ofRat_natCast]
  exact ofRat_lt.mpr hn
```

The usual consequences (`1/(n+1) < ε`; `D / 2ⁿ < ε`) are proved once for *any* Archimedean
ordered field and then used for both ℚ and ℝ.

#theorem("Density of ℚ")[Between any two reals `x < y` there is a rational.]

```lean
/-- **Density of ℚ in ℝ.** Between two distinct reals lies a rational. -/
theorem exists_rat_between {x y : ℝ} (h : x < y) : ∃ q : ℚ, x < ofRat q ∧ ofRat q < y := by
  obtain ⟨f, rfl⟩ := exists_rep x
  obtain ⟨δ, hδ, hδy⟩ := exists_pos_rat_lt (sub_pos.mpr h)
  obtain ⟨n, hn⟩ := (approx f (third_pos hδ)).exists
  refine ⟨f.seq n + δ / 2, ?_, ?_⟩
  all_goals
    have r1 : δ / 3 < δ / 2 := by olinarith
    have r2 : δ / 3 + δ / 2 < δ := by olinarith
    have t1 := ofRat_lt.mpr r1
    have t2 := ofRat_lt.mpr r2
    rw [ofRat_add] at t2
    have a := abs_le.mp hn
    rw [ofRat_add]
    olinarith
```

#idea[Let `x` be represented by the Cauchy sequence `f`, and pick a rational `δ` with
`0 < δ < y - x`. By `approx`, some `f n` is within `δ/3` of `x`. Then `q = f n + δ/2`
satisfies `x < q < y`. The remaining inequalities are discharged by `olinarith`.]

= Completeness: the least-upper-bound property

```lean
/-- `L` is the least upper bound (supremum) of `S`. -/
def IsLUB (S : Set ℝ) (L : ℝ) : Prop := UpperBound S L ∧ ∀ b, UpperBound S b → L ≤ b
```

#theorem("Least-upper-bound property")[Every nonempty set of reals that is bounded above has a least upper bound.]

```lean
/-- **Least-upper-bound property of ℝ (completeness).** -/
theorem exists_lub (S : Set ℝ) (hne : Set.Nonempty S) (hbdd : BddAbove S) : ∃ L, IsLUB S L := by
  ⋯
```

#idea[Choose a rational upper bound `u₀` and a rational non-upper-bound `l₀`, and bisect with
*rational* endpoints: keep the left half when its midpoint is an upper bound, and the right
half otherwise.

```lean
open Classical in
/-- The bisection sequence of rational intervals. -/
noncomputable def step (p : ℚ × ℚ) : ℚ × ℚ :=
  if UpperBound S (ofRat ((p.1 + p.2) / 2)) then (p.1, (p.1 + p.2) / 2) else ((p.1 + p.2) / 2, p.2)
```

By induction, `uₙ` is always an upper bound, `lₙ` never is, and `uₙ - lₙ = (u₀ - l₀)/2ⁿ`. The
intervals are nested, so `(uₙ)` is a Cauchy sequence *of rationals*, which is by definition
a real number `L`. The approximation lemma then shows that `L` is an upper bound: otherwise
some `uₙ` would lie below an element of the set. It also shows that `L` is the least one:
otherwise some `lₙ` would be an upper bound. The Cauchy-sequence construction pays off here,
since no separate completeness argument is needed.]

We then define `sSup S` and `sInf S` by choice and record their characteristic properties:
`le_sSup`, `sSup_le`, and the approximation property `exists_gt_of_lt_sSup`.

= Cardinality

```lean
/-- `α` and `β` have the same cardinality. -/
def Equinumerous (α β : Type) : Prop := ∃ f : α → β, Bijective f
```

```lean
/-- A type is countable if it injects into `ℕ`. -/
def Countable (α : Type) : Prop := CardLE α Nat
```

*Countable sets.* ℕ×ℕ injects into ℕ by Cantor's pairing `(a, b) ↦ T(a+b) + a`, where `T`
gives the triangular numbers. Products of countable types are therefore countable. ℤ is even
*in bijection* with ℕ via `0, -1, 1, -2, 2, …`. ℚ is countable because choosing a
representing fraction gives an injection `ℚ → ℤ × ℤ`.

```lean
/-- **ℤ is countably infinite.** -/
theorem countablyInfinite_int : CountablyInfinite Int := by
  ⋯
```

```lean
/-- **ℚ is countable.** -/
theorem countable_rat : Countable ℚ := by
  ⋯
```

#theorem("Cantor")[No map `α → Set α` is surjective; hence $|alpha| < |cal(P)(alpha)|$.]

```lean
/-- **Cantor's theorem.** There is no surjection from a type onto its power set. -/
theorem cantor (α : Type) (f : α → Set α) : ¬ Surjective f := by
  intro hf
  let D : Set α := fun x => x ∉ f x
  obtain ⟨d, hd⟩ := hf D
  have h : d ∈ D ↔ d ∉ f d := Iff.rfl
  rw [hd] at h
  by_cases hD : d ∈ D
  · exact h.mp hD hD
  · exact hD (h.mpr hD)
```

#theorem("ℝ is uncountable")[No sequence `ℕ → ℝ` is surjective.]

#idea[Given `f`, build nested closed intervals starting from `[0, 1]`. At step `n`, keep an
outer third that avoids `f n`:

```lean
/-- Keep the outer third of `I = [a, b]` that does not contain `p`. -/
noncomputable def third (p : ℝ) (I : ℝ × ℝ) : ℝ × ℝ :=
  if p < I.2 - (I.2 - I.1) / 3 then (I.2 - (I.2 - I.1) / 3, I.2) else (I.1, I.1 + (I.2 - I.1) / 3)
```

The supremum `x` of the left endpoints lies in every interval (completeness), so `x ≠ f n`
for every `n`.]

```lean
/-- **ℝ is uncountable.** -/
theorem real_uncountable : ¬ Countable ℝ := by
  intro h
  obtain ⟨f, hf⟩ := (countable_iff_exists_surjective (0 : ℝ)).mp h
  exact not_surjective_nat_real f hf
```

The file closes with the pigeonhole principle (`n+1` pigeons in `n` holes, and the
corollary that there is no injection `Fin (n+1) → Fin n`) and the infinitude of ℕ.

= Sequences

```lean
/-- The sequence `a` converges to `L`. -/
def ConvergesTo (a : Nat → ℝ) (L : ℝ) : Prop := ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → |a n - L| < ε
```

The basic toolkit is proved in the usual ε/2 style:
- uniqueness of limits;
- convergent sequences are bounded;
- the *algebraic limit theorem* (`add`, `sub`, `neg`, `mul`, `inv` for nonzero limits,
  `div`);
- the *order limit theorem* (`le_of_le`) and the *squeeze theorem*;
- `1/(n+1) → 0`.

As an example, addition:

```lean
theorem add (ha : ConvergesTo a L) (hb : ConvergesTo b M) :
    ConvergesTo (fun n => a n + b n) (L + M) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have e : a n + b n - (L + M) = (a n - L) + (b n - M) := by oring
  rw [e]
  have := lt_of_le_of_lt (abs_add _ _) (add_lt_add (h₁ n (by omega)) (h₂ n (by omega)))
  rwa [add_halves] at this
```

#theorem("Monotone Convergence")[A bounded increasing sequence converges, to the supremum of its terms.]

```lean
/-- **Monotone Convergence Theorem** (increasing case): a bounded-above increasing
sequence converges, to the supremum of its values. -/
theorem monotone_convergence {a : Nat → ℝ} (hinc : Increasing a) (hbdd : ∃ M, ∀ n, a n ≤ M) :
    ConvergesTo a (sSup fun x => ∃ n, x = a n) := by
  ⋯
```

*Subsequences* are given by index maps `φ : ℕ → ℕ` with `φ n < φ (n+1)`. The *monotone
subsequence lemma* uses "peaks" (indices beyond which no term is larger). If there are
infinitely many peaks, they form a decreasing subsequence. Otherwise, past the last peak we
can always climb, which gives an increasing subsequence. Both are built by recursion on
`Classical.choose`.

```lean
/-- **Monotone subsequence lemma.** Every sequence has a monotone subsequence. -/
theorem exists_monotone_subseq (a : Nat → ℝ) :
    ∃ φ : Nat → Nat, StrictMonoNat φ ∧
      ((∀ n, a (φ n) ≤ a (φ (n + 1))) ∨ (∀ n, a (φ (n + 1)) ≤ a (φ n))) := by
  ⋯
```

#theorem("Bolzano–Weierstrass")[Every bounded sequence has a convergent subsequence.]

```lean
/-- **Bolzano–Weierstrass theorem.** Every bounded sequence has a convergent subsequence. -/
theorem bolzano_weierstrass {a : Nat → ℝ} (hb : BoundedSeq a) :
    ∃ φ : Nat → Nat, StrictMonoNat φ ∧ Convergent (fun n => a (φ n)) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨φ, hφ, hmono | hmono⟩ := exists_monotone_subseq a
  · refine ⟨φ, hφ, _, monotone_convergence hmono ⟨M, fun n => ?_⟩⟩
    exact le_trans (le_abs_self _) (hM _)
  · refine ⟨φ, hφ, monotone_convergence_dec hmono ⟨-M, fun n => ?_⟩⟩
    exact le_trans (neg_le_neg (hM _)) (neg_abs_le _)
```

#theorem("Cauchy criterion")[A sequence of reals converges if and only if it is Cauchy.]

```lean
/-- **Cauchy criterion.** A sequence of reals converges iff it is Cauchy. -/
theorem cauchy_iff_convergent {a : Nat → ℝ} : CauchySeq a ↔ Convergent a := by
  ⋯
```

(Cauchy ⇒ bounded ⇒ a convergent subsequence by BW ⇒ the whole sequence converges.)

= Topology of the real line

```lean
/-- `U` is open if every point of `U` has an ε-neighbourhood inside `U`. -/
def IsOpen (U : Set ℝ) : Prop := ∀ x, x ∈ U → ∃ ε, 0 < ε ∧ nbhd x ε ⊆ U
```

```lean
/-- `x` is a limit point of `A`: every neighbourhood of `x` meets `A` away from `x`. -/
def LimitPoint (A : Set ℝ) (x : ℝ) : Prop := ∀ ε, 0 < ε → ∃ y, y ∈ A ∧ y ≠ x ∧ |y - x| < ε
```

```lean
/-- `F` is closed if it contains all its limit points. -/
def IsClosed (F : Set ℝ) : Prop := ∀ x, LimitPoint F x → x ∈ F
```

```lean
/-- The interior: points with a neighbourhood inside `A`. -/
def interior (A : Set ℝ) : Set ℝ := fun x => ∃ ε, 0 < ε ∧ nbhd x ε ⊆ A
```

```lean
/-- The closure: `A` together with its limit points. -/
def closure (A : Set ℝ) : Set ℝ := A ∪ (fun x => LimitPoint A x)
```

Proved properties:
- arbitrary unions and finite intersections of open sets are open;
- limit points are exactly limits of sequences in `A` avoiding `x`;
- a set is closed iff its complement is open (below), and iff it contains the limits of its
  convergent sequences;
- the interior is the largest open subset, and the closure is the smallest closed superset;
- `(closure A)ᶜ = interior Aᶜ`;
- the closure of ℚ is ℝ (density again).

```lean
/-- **A set is closed iff its complement is open.** -/
theorem isClosed_iff_isOpen_compl {F : Set ℝ} : IsClosed F ↔ IsOpen Fᶜ := by
  ⋯
```

== Compactness and Heine–Borel

Compactness is the open-cover definition. The cover is indexed by an arbitrary type `ι`, and
a finite subcover is a `Finset ι`:

```lean
/-- `K` is compact: every open cover has a finite subcover. -/
def IsCompact (K : Set ℝ) : Prop :=
  ∀ (ι : Type) (U : ι → Set ℝ), (∀ i, IsOpen (U i)) → K ⊆ iUnion U →
    ∃ F : Finset ι, K ⊆ Finset.biUnion F U
```

```lean
/-- `K` is sequentially compact: every sequence in `K` has a subsequence converging in `K`. -/
def SeqCompact (K : Set ℝ) : Prop :=
  ∀ a : Nat → ℝ, (∀ n, a n ∈ K) →
    ∃ φ : Nat → Nat, StrictMonoNat φ ∧ ∃ L, L ∈ K ∧ ConvergesTo (fun n => a (φ n)) L
```

#idea[*`[a, b]` is compact.* Let `S` be the set of `t ∈ [a, b]` for which `[a, t]` has a finite
subcover, and let `c = sup S`. The point `c` lies in some open `Uⱼ`, which contains
`(c - ε, c + ε)`. Some `t ∈ S` is bigger than `c - ε`, so adding `Uⱼ` to the subcover of
`[a, t]` covers `[a, min (c + ε/2) b]`. That point therefore belongs to `S`, which forces
`c = b`.]

```lean
/-- **Closed bounded intervals are compact.** -/
theorem Icc_isCompact (a b : ℝ) : IsCompact (Icc a b) := by
  ⋯
```

Compact sets are bounded: cover by the intervals `(-n, n)`. Compact sets are closed: if a
limit point `x` were missing, the sets `{y : |y - x| > 1/(n+1)}` would cover the set with
no finite subcover. A closed subset of a compact set is compact: add the complement to the
cover, indexing by `Option ι`. Together these give:

#theorem("Heine–Borel")[A set of reals is compact iff it is closed and bounded.]

```lean
/-- **Heine–Borel theorem.** A set of reals is compact iff it is closed and bounded. -/
theorem heine_borel {K : Set ℝ} : IsCompact K ↔ IsClosed K ∧ Bounded K := by
  constructor
  · intro hK; exact ⟨hK.isClosed, hK.bounded⟩
  · rintro ⟨hcl, M, hM⟩
    exact (Icc_isCompact (-M) M).of_isClosed_subset hcl fun x hx => abs_le.mp (hM x hx)
```

Using Bolzano–Weierstrass we also prove that compactness coincides with sequential
compactness, and that is the form used for the Extreme Value Theorem:

```lean
/-- Compactness and sequential compactness coincide. -/
theorem isCompact_iff_seqCompact {K : Set ℝ} : IsCompact K ↔ SeqCompact K := by
  ⋯
```

= Functional limits and continuity

== Functional limits

```lean
/-- `lim_{x → c} f x = L`, for `x` ranging over `A`. -/
def FunLimit (f : ℝ → ℝ) (A : Set ℝ) (c L : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, x ∈ A → 0 < |x - c| → |x - c| < δ → |f x - L| < ε
```

The *sequential criterion* reduces everything about functional limits to sequences, so the
algebraic limit theorem for functions (sums, products, quotients) is a one-liner on top of
the one for sequences:

```lean
/-- **Sequential criterion for functional limits.** -/
theorem funLimit_iff_seq {f : ℝ → ℝ} {A : Set ℝ} {c L : ℝ} :
    FunLimit f A c L ↔ ∀ x : Nat → ℝ, (∀ n, x n ∈ A ∧ x n ≠ c) → ConvergesTo x c →
      ConvergesTo (fun n => f (x n)) L := by
  ⋯
```

```lean
/-- **Algebraic limit theorem** for functional limits: products. -/
theorem mul (hf : FunLimit f A c L) (hg : FunLimit g A c M) :
    FunLimit (fun x => f x * g x) A c (L * M) :=
  funLimit_iff_seq.mpr fun x hx hconv =>
    (funLimit_iff_seq.mp hf x hx hconv).mul (funLimit_iff_seq.mp hg x hx hconv)
```

== Continuity

```lean
/-- `f` is continuous at `c`, relative to the domain `A`. -/
def ContinuousAt (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, x ∈ A → |x - c| < δ → |f x - f c| < ε
```

Continuity has the sequential characterization `continuousAt_iff_seq`. At limit points of
the domain it is equivalent to `lim_{x→c} f x = f c`. It is preserved by `+ - × ÷`,
composition and powers.

#theorem("Intermediate Value Theorem")[If `f` is continuous on `[a, b]` and `f a < y < f b`, then `f c = y` for some `c ∈ (a, b)`.]

```lean
/-- **Intermediate Value Theorem.** If `f` is continuous on `[a, b]` and
`f a < y < f b`, then `f c = y` for some `c ∈ (a, b)`. -/
theorem intermediate_value {f : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a < y) (hb : y < f b) : ∃ c, a < c ∧ c < b ∧ f c = y := by
  ⋯
```

#idea[Let `c = sup {x ∈ [a, b] : f x < y}`. If `f c < y`, continuity pushes the set a little
to the right of `c`. If `f c > y`, continuity gives a neighbourhood of `c` on which `f > y`,
which contradicts the approximation property of the supremum. Hence `f c = y`.]

#theorem("Extreme Value Theorem")[A continuous function on a nonempty compact set attains its maximum and minimum.]

```lean
/-- **Extreme Value Theorem.** A continuous function on a nonempty compact set attains
its maximum and its minimum. -/
theorem extreme_value {f : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hne : Set.Nonempty K)
    (hf : ContinuousOn f K) :
    (∃ c, c ∈ K ∧ ∀ x, x ∈ K → f x ≤ f c) ∧ (∃ d, d ∈ K ∧ ∀ x, x ∈ K → f d ≤ f x) := by
  ⋯
```

#idea[The image `f(K)` is compact (via sequential compactness), hence closed and bounded, so
it contains its supremum and infimum.]

#theorem(none)[Continuous on compact ⇒ uniformly continuous.]

```lean
/-- **A continuous function on a compact set is uniformly continuous.** -/
theorem IsCompact.uniformlyContinuousOn {f : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) : UniformlyContinuousOn f K := by
  ⋯
```

(If not, there are `xₙ, yₙ` with `|xₙ - yₙ| < 1/(n+1)` but `|f xₙ - f yₙ| ≥ ε`. Pass to
a convergent subsequence and apply continuity at the common limit.)

= Differentiation

```lean
/-- `f` has derivative `d` at `c`. -/
def HasDerivAt (f : ℝ → ℝ) (d c : ℝ) : Prop :=
  FunLimit (fun x => (f x - f c) / (x - c)) univ c d
```

Functions are total maps `ℝ → ℝ`, and hypotheses say *where* they are differentiable. Every
derivative rule is proved through *Carathéodory's characterisation*: `f` is differentiable
at `c` iff `f x - f c = φ x · (x - c)` for some `φ` continuous at `c`, with `φ c = f'(c)`.

```lean
/-- **Carathéodory's characterisation of the derivative.** -/
theorem hasDerivAt_iff {f : ℝ → ℝ} {d c : ℝ} :
    HasDerivAt f d c ↔ ∃ φ : ℝ → ℝ, ContinuousAt φ univ c ∧ φ c = d ∧
      ∀ x, f x - f c = φ x * (x - c) := by
  ⋯
```

With it the product and chain rules become short algebra:

```lean
/-- **Chain rule.** -/
theorem comp (hg : HasDerivAt g e (f c)) (hf : HasDerivAt f d c) :
    HasDerivAt (fun x => g (f x)) (e * d) c := by
  obtain ⟨φ, hφ, hφc, hfφ⟩ := hasDerivAt_iff.mp hf
  obtain ⟨ψ, hψ, hψc, hgψ⟩ := hasDerivAt_iff.mp hg
  refine hasDerivAt_iff.mpr ⟨fun x => ψ (f x) * φ x,
    (hψ.comp hf.continuousAt (fun _ _ => trivial)).mul hφ, by show ψ (f c) * φ c = _; rw [hφc, hψc],
    fun x => ?_⟩
  show g (f x) - g (f c) = ψ (f x) * φ x * (x - c)
  rw [hgψ (f x), hfφ x]; oring
```

#theorem("Interior extremum (Fermat)")[At an interior maximum or minimum, the derivative is `0`.]

```lean
/-- **Interior extremum theorem (Fermat).** At an interior maximum the derivative vanishes. -/
theorem deriv_eq_zero_of_max {f : ℝ → ℝ} {a b c d : ℝ} (hac : a < c) (hcb : c < b)
    (hmax : ∀ x, a < x → x < b → f x ≤ f c) (hd : HasDerivAt f d c) : d = 0 := by
  ⋯
```

#theorem("Rolle")[If `f` is continuous on `[a, b]`, differentiable on `(a, b)` and `f a = f b`, then `f' c = 0` for some `c ∈ (a, b)`.]

```lean
/-- **Rolle's theorem.** -/
theorem rolle {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x, a < x → x < b → HasDerivAt f (f' x) x) (hfab : f a = f b) :
    ∃ c, a < c ∧ c < b ∧ f' c = 0 := by
  ⋯
```

#idea[By the EVT, `f` attains a maximum and a minimum on `[a, b]`. If either is attained
inside, Fermat applies. Otherwise both are at the endpoints, `f` is constant, and the
midpoint works.]

#theorem("Mean Value Theorem")[]

```lean
/-- **Mean Value Theorem.** -/
theorem mean_value {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x, a < x → x < b → HasDerivAt f (f' x) x) :
    ∃ c, a < c ∧ c < b ∧ f' c = (f b - f a) / (b - a) := by
  let s := (f b - f a) / (b - a)
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  let h : ℝ → ℝ := fun x => f x - s * (x - a)
  have hcont' : ContinuousOn h (Icc a b) :=
    hcont.sub fun c _ => (ContinuousAt.const _ _ s).mul ((ContinuousAt.id _ _).sub (ContinuousAt.const _ _ _))
  have hderiv' : ∀ x, a < x → x < b → HasDerivAt h (f' x - s) x := fun x h₁ h₂ =>
    ((hderiv x h₁ h₂).sub (((HasDerivAt.id x).sub (HasDerivAt.const a x)).const_mul s)).congr_deriv
      (by oring)
  have hha : h a = h b := by
    show f a - s * (a - a) = f b - s * (b - a)
    rw [show s * (b - a) = f b - f a from div_mul_cancel _ hba]; oring
  obtain ⟨c, h₁, h₂, hc⟩ := rolle hab hcont' hderiv' hha
  exact ⟨c, h₁, h₂, eq_of_sub_eq_zero hc⟩
```

We also prove *Cauchy's generalised MVT*. As corollaries, a zero derivative forces a
constant function, and a positive derivative forces a strictly increasing one.

= Taylor's theorem

The successive derivatives are given as a family `F : ℕ → ℝ → ℝ` with `F 0 = f`. The Taylor
polynomial of order `n` about `t`, evaluated at `b`, is built from:

```lean
/-- The `k`-th Taylor term about `t`, evaluated at `b`. -/
noncomputable def taylorTerm (k : Nat) (t : ℝ) : ℝ := F k t * invFact k * (b - t) ^ k
```

```lean
/-- The Taylor polynomial of order `n` about `t`, evaluated at `b`. -/
noncomputable def taylorPoly (n : Nat) (t : ℝ) : ℝ := sumRange (fun k => taylorTerm F b k t) (n + 1)
```

#theorem("Taylor, Lagrange remainder")[
$ f(b) = sum_(k=0)^n (f^((k))(a)) / (k!) (b - a)^k + (f^((n+1))(c)) / ((n+1)!) (b-a)^(n+1) $
for some $c in (a, b)$.]

```lean
theorem taylorPoly_self (n : Nat) : taylorPoly F b n b = F 0 b := by
  ⋯
```

#idea[Put `g t = f b - P t - M (b - t)^(n+1)`, where `P t` is the Taylor polynomial about
`t` and `M` is chosen so that `g a = 0`. Also `g b = 0`. The derivative of the `k`-th Taylor
term is `A k - A (k-1)`, where `A k t = F (k+1) t / k! · (b - t)^k`, so `P'` *telescopes* to
`A n`. Rolle's theorem gives `c` with `g' c = 0`, i.e. `M (n+1) (b-c)^n = A n c`, which
forces `M = F (n+1) c / (n+1)!`.]

= Riemann integration

== Partitions as sorted lists

A partition of `[a, b]` is a list `[x₁, …, xₙ]` with `a ≤ x₁ ≤ ⋯ ≤ xₙ = b`:

```lean
/-- `l = [x₁, …, xₙ]` is a partition of `[a, b]`: `a ≤ x₁ ≤ ⋯ ≤ xₙ = b` (`a = b` if `l = []`). -/
def IsPartition : ℝ → ℝ → List ℝ → Prop
  | a, b, [] => a = b
  | a, b, x :: l => a ≤ x ∧ IsPartition x b l
```

Lower and upper Darboux sums, and Riemann sums with an arbitrary *tag function*, are defined
by recursion on the list:

```lean
/-- Lower Darboux sum `L(f, P)` of a partition starting at `a`. -/
noncomputable def lowerSum (f : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, x :: l => infOn f a x * (x - a) + lowerSum f x l
```

```lean
/-- A tag function: `tag u v ∈ [u, v]` whenever `u ≤ v`. -/
def IsTag (tag : ℝ → ℝ → ℝ) : Prop := ∀ u v, u ≤ v → u ≤ tag u v ∧ tag u v ≤ v
```

```lean
/-- Riemann sum `R(f, P, tag) = ∑ f(tagᵢ) (xᵢ - xᵢ₋₁)`. -/
noncomputable def riemannSum (f : ℝ → ℝ) (tag : ℝ → ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, x :: l => f (tag a x) * (x - a) + riemannSum f tag x l
```

Here `infOn f u v = sInf (f '' [u, v])` and `supOn` is analogous. For bounded `f` we get
`L(f, P) ≤ R(f, P, t) ≤ U(f, P)`.

== Common refinements by sorted insertion

The standard proof of `L(f, P) ≤ U(f, Q)` passes through a common refinement of `P` and `Q`.
With list partitions this could be painful, but a simple observation makes it easy: *sorted
insertion commutes*.

```lean
open Classical in
/-- Insert a point into a sorted list. -/
noncomputable def ins (y : ℝ) : List ℝ → List ℝ
  | [] => [y]
  | x :: l => if y ≤ x then y :: x :: l else x :: ins y l
```

```lean
/-- Sorted insertion commutes. -/
theorem ins_comm (x y : ℝ) : ∀ l : List ℝ, ins x (ins y l) = ins y (ins x l)
  ⋯
```

Inserting one point raises lower sums and lowers upper sums, since the infimum over a
smaller interval is larger. Inserting all points of `P` into `Q` is the same as inserting
those of `Q` into `P` (`insAll_swap`), so the result refines both:

```lean
/-- **Every lower sum is below every upper sum** (via the common refinement). -/
theorem lowerSum_le_upperSum' {a b : ℝ} {P Q : List ℝ} (hP : IsPartition a b P)
    (hQ : IsPartition a b Q) (hf : BddOn f a b) : lowerSum f a P ≤ upperSum f a Q := by
  have hR : IsPartition a b (insAll Q P) := hP.insAll hQ.bounds
  calc lowerSum f a P ≤ lowerSum f a (insAll Q P) := lowerSum_le_insAll hP hf hQ.bounds
    _ ≤ upperSum f a (insAll Q P) := lowerSum_le_upperSum hR hf
    _ = upperSum f a (insAll P Q) := by rw [insAll_swap hP hQ]
    _ ≤ upperSum f a Q := upperSum_insAll_le hQ hf hP.bounds
```

== Integrability and Riemann's criterion

```lean
/-- The lower integral `sup_P L(f, P)`. -/
noncomputable def lowerIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (lowerSums f a b)
```

```lean
/-- `f` is (Riemann) integrable on `[a, b]`. -/
def IntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ BddOn f a b ∧ lowerIntegral f a b = upperIntegral f a b
```

```lean
/-- The integral `∫ₐᵇ f`. -/
noncomputable def integral (f : ℝ → ℝ) (a b : ℝ) : ℝ := upperIntegral f a b
```

#theorem("Riemann's integrability criterion")[A bounded `f` is integrable on `[a, b]` iff for every `ε > 0` there is a partition with `U(f, P) - L(f, P) < ε`.]

```lean
/-- **Riemann's integrability criterion.** -/
theorem integrable_iff (hab : a ≤ b) (hf : BddOn f a b) :
    IntegrableOn f a b ↔
      ∀ ε, 0 < ε → ∃ P, IsPartition a b P ∧ upperSum f a P - lowerSum f a P < ε := by
  ⋯
```

A corollary states the Riemann-sum form: for integrable `f` there is a partition all of whose
refinements, with any tags, give Riemann sums within `ε` of the integral
(`riemannSum_approx`).

#theorem(none)[Continuous functions on `[a, b]` are integrable, and their Riemann sums over uniform partitions converge to the integral.]

```lean
/-- **Continuous functions are integrable.** -/
theorem integrable_of_continuous {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntegrableOn f a b := by
  ⋯
```

```lean
/-- For continuous `f`, Riemann sums over uniform partitions (with any tags) converge to
the integral. -/
theorem riemannSum_tendsto_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {tag : ℝ → ℝ → ℝ} (htag : IsTag tag) :
    ConvergesTo (fun n => riemannSum f tag a (unif a ((b - a) / ((n : ℝ) + 1)) (n + 1)))
      (integral f a b) := by
  ⋯
```

#idea[By uniform continuity, pick `δ` such that `f` varies by less than `ε/(2(b-a))` on
intervals shorter than `δ`. On a uniform partition with mesh `< δ`, each piece contributes
at most that oscillation times its length, so `U - L ≤ ε/2`.]

== Additivity and the Fundamental Theorem of Calculus

```lean
/-- **Additivity of the integral.** If `f` is integrable on `[a, c]` and `a ≤ b ≤ c`, then
`f` is integrable on `[a, b]` and `[b, c]` and `∫ₐᶜ f = ∫ₐᵇ f + ∫ᵦᶜ f`. -/
theorem IntegrableOn.split (h : IntegrableOn f a c) (hab : a ≤ b) (hbc : b ≤ c) :
    IntegrableOn f a b ∧ IntegrableOn f b c ∧ integral f a c = integral f a b + integral f b c := by
  ⋯
```

The proof shows that lower and upper integrals are *each* additive: split a partition at
`b` after inserting `b`, and concatenate partitions of `[a, b]` and `[b, c]`.

#theorem("FTC, part 1")[If `f` is integrable on `[a, b]`, `F` is continuous on `[a, b]` and `F' = f` on `(a, b)`, then $integral_a^b f = F(b) - F(a)$.]

```lean
/-- **Fundamental Theorem of Calculus, part 1** (evaluation). If `f` is integrable on
`[a, b]` and `F' = f` on `(a, b)` with `F` continuous on `[a, b]`, then
`∫ₐᵇ f = F b - F a`. -/
theorem ftc_evaluation {f F : ℝ → ℝ} {a b : ℝ} (hf : IntegrableOn f a b)
    (hF : ContinuousOn F (Icc a b)) (hderiv : ∀ x, a < x → x < b → HasDerivAt F (f x) x) :
    integral f a b = F b - F a := by
  ⋯
```

#idea[On each piece `[u, v]` of any partition, the MVT gives `F v - F u = f(c)(v - u)` with
`inf f ≤ f(c) ≤ sup f`. Summing gives `L(f, P) ≤ F(b) - F(a) ≤ U(f, P)` for *every* `P`,
so `F(b) - F(a)` lies between the lower and upper integrals, which are equal.]

#theorem("FTC, part 2")[If `f` is integrable on `[a, b]`, then $G(x) = integral_a^x f$ is continuous on `[a, b]`. If moreover `f` is continuous at `c ∈ (a, b)`, then `G'(c) = f(c)`.]

```lean
/-- **Fundamental Theorem of Calculus, part 2** (continuity). If `f` is integrable on
`[a, b]`, then `G x = ∫ₐˣ f` is continuous on `[a, b]`. -/
theorem ftc_continuous {f : ℝ → ℝ} {a b : ℝ} (hf : IntegrableOn f a b) :
    ContinuousOn (fun x => integral f a x) (Icc a b) := by
  ⋯
```

```lean
/-- **Fundamental Theorem of Calculus, part 2** (differentiation). If `f` is integrable on
`[a, b]` and continuous at `c ∈ (a, b)`, then `G x = ∫ₐˣ f` is differentiable at `c` with
`G'(c) = f(c)`. -/
theorem ftc_derivative {f : ℝ → ℝ} {a b c : ℝ} (hf : IntegrableOn f a b) (hc₁ : a < c) (hc₂ : c < b)
    (hcont : ContinuousAt f (Icc a b) c) : HasDerivAt (fun x => integral f a x) (f c) c := by
  ⋯
```

#idea[By additivity, `G x - G c = ∫_c^x f`. When `|x - c|` is small, `f` stays within `ε/2`
of `f(c)` on the interval between `c` and `x`, so the integral is within
`(ε/2)|x - c|` of `f(c)(x - c)`. Dividing by `x - c` finishes the proof.]

= Design notes

*Classical logic throughout.* `abs`, `max`, `sSup`, the inverse on ℝ, sorted insertion and
many constructions use `Classical.choice` or classical `if`. This matches textbook practice
and is the reason ℝ is `noncomputable`.

*One algebraic interface.* After the construction files, ℚ and ℝ are only used through
`OrderedField`. Every lemma about inequalities, absolute values and sums is written once, and
the tactics apply to both.

*Domains as sets.* Functions are total, `f : ℝ → ℝ`. Limits and continuity are taken
*relative to a domain* `A : Set ℝ`, as in Abbott's _Understanding Analysis_. Derivatives are
two-sided limits in ℝ, and theorems state where they are required: on `(a, b)` for Rolle and
the MVT, on `[a, b]` for Taylor.

*Partitions as lists.* Representing partitions as sorted lists made Darboux sums structurally
recursive. Refinement came almost for free from the commutation of sorted insertion, and
splitting and concatenation became list operations. A "function on `Fin n`" representation
would have needed far more index arithmetic.

*Verified automation.* The two tactics are small (about 800 lines together, proofs included)
but carry most of the routine algebra in the roughly 5,900 lines of mathematics. Because they work by reflection,
they add no trusted code.

*Size.* About 6,700 lines of Lean in 18 files, with some 840 theorems. `#print axioms` on the headline theorems
(completeness, Archimedean property, density, uncountability, Heine–Borel, BW, IVT, EVT,
Rolle, MVT, Taylor, Riemann's criterion, FTC) reports only
`[propext, Classical.choice, Quot.sound]`.
