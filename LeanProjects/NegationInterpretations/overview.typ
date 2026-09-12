#set page(paper: "a4", margin: 2.2cm)
#set text(font: "New Computer Modern", size: 11pt)
#set par(justify: true)
#set heading(numbering: "1.1")
#show heading: it => {
  v(0.6em)
  it
  v(0.3em)
}

#align(center)[
  #text(size: 17pt, weight: "bold")[
    On the Computational Interpretation of Negation
  ]
  #v(0.3em)
  #text(size: 12pt)[A formalization, after Parigot (CSL 2000)]
  #v(0.8em)
]

#align(center)[
  #box(width: 80%)[
    #set align(left)
    #set text(size: 10pt, style: "italic")
    *Abstract.* We give an overview, in the manner of the paper it formalizes, of a
    Lean 4 development covering four calculi from Parigot's "On the Computational
    Interpretation of Negation": typed $λ$-calculus with the classical rule
    $¬¬A ⊆ A$, plain λμ-calculus, symmetric λμ-calculus, and Barbanera–Berardi's
    symmetric $λ$-calculus. For each we recall the types, terms, typing rules and
    reduction rules, and record which correctness properties were mechanically
    verified — most notably full subject reduction for the two symmetric calculi,
    obtained via a generalized substitution lemma. We close with the two
    formalization decisions that shaped the code throughout: representing terms
    with de Bruijn indices, and splitting each calculus into a mutual pair of
    *terms* and *commands* rather than a single fused syntax.
  ]
]

#v(1em)

= Introduction

A negation is *involutive* when $¬¬A = A$, definitionally or up to a fixed
isomorphism. Intuitionistic negation, defined as $A → bot$, is not involutive:
$¬¬A$ and $A$ are different types connected only by a one-way map. Classical
logic proves $¬¬A ⊆ A$ (double-negation elimination), so a natural question for
the Curry–Howard correspondence is whether this rule, too, has a sensible
*computational* reading — a reduction behaviour, not just a provability fact.

The paper's answer has two parts. First, a negative one (@sec-naive): naively
adding $¬¬A ⊆ A$ to typed $λ$-calculus breaks it, in two independent ways, and
the reason is structural — an involutive negation forces *application* itself to
become symmetric, which the usual $→$-elimination rule cannot be. Second, a
positive one (@sec-symmetric): if instead one starts from λμ-calculus — whose
$μ$/named-term machinery already gives $→$ an asymmetric, control-flavoured
computational reading — and reuses that *same* machinery for negation, the
result is a calculus with a well-behaved involutive negation, at the cost of
collapsing to a single sort of variable and giving up confluence.

Sections 2–5 below track the paper's own four systems in order; §6 records how
each was represented in Lean, and where the formalization had to make a choice
the paper leaves informal.

= Classical negation, naively <sec-naive>

/-- `f : A → B, x : A` (index 0 is `x`, index 1 is `f`). -/
== The system $S_(→, ¬, ⊥)^*$

Types are built from atoms $P$ using $→$, $¬$ and a distinguished atomic type
$⊥$:
$ A ::= P | A → B | ¬A | ⊥ $
with $¬A$ *defined* as $A → ⊥$ — so this is ordinary intuitionistic typed
$λ$-calculus, $S_(→,¬,⊥)$, with one added rule turning it classical:
$ (Γ ⊢ u : ¬¬A) / (Γ ⊢ u : A) quad "(written " ¬¬A ⊆ A ")" $
Terms are the usual $x$, $λ x . u$, $(t) u$ — negation introduces and eliminates
through the *same* two formers as implication, just at a different type:
$ (Γ\, x:A ⊢ u : ⊥) / (Γ ⊢ λ x . u : ¬A) quad quad (Γ_1 ⊢ u : ¬A quad Γ_2 ⊢ v : A) / (Γ_1 \, Γ_2 ⊢ (u) v : ⊥) $
This already signals the trouble to come: $¬$-introduction is syntactically
$λ$-abstraction and $¬$-elimination is application, so *the same term* can carry
an $→$-typing derivation or a $¬$-typing derivation depending only on which type
is being checked against.

== Two obstacles

*Proposition (non-normalization).* Let
`θ = λf.λx.(λk.(k)f)(f)x`. For every $n$, $θ$ is typable at $C^(n+2)$ (where
$C^1 = C$, $C^(n+1) = C^n → C^n$), so in particular $((θ) θ) θ$ is typable. Yet
it is not normalizable: $θ$ takes one $β$-step to `θ₁ = λf.λx.((f)x)f`, and
$((θ_1) θ_1) θ_1$ reduces, in exactly two steps, back to itself —
a typable term sitting on a reduction cycle.

*Proposition (subject reduction fails).* Take $f : A→B$, $x : A$. The term
`(λk.(k)f)x` is typable at $B$ using $¬¬(A→B) ⊆ A→B$ to retype `λk.(k)f`
as a function; one $β$-step reduces it to `(x)f`, which is *not* typable in
the same context at any type at all — `x`'s only possible type is the atom
$A$, and an atom can never be an arrow or a negation. Reduction here silently
turns a well-typed program into ill-typed nonsense.

Both failures trace to the same root, visible in the derivation
$ (k:¬(A→B) ⊢ k : ¬(A→B) quad f:A→B ⊢ f:A→B) / (k:¬(A→B)\, f:A→B ⊢ (k)f : ⊥) $
$ ==> quad (f : A→B ⊢ λ k . (k) f : ¬¬(A→B)) / (f:A→B ⊢ λ k . (k) f : A→B) quad "(via " ¬¬A ⊆ A ")" $
— adding the trivial classical rule is, at the level of terms, exactly the same
as adding a *second, symmetric* elimination rule for $→$:
$ (Γ_1 ⊢ u : A→B quad Γ_2 ⊢ v : A) / (Γ_1\, Γ_2 ⊢ (v) u : B) $
next to the usual one. Application for $→$ cannot honestly be made symmetric,
so an involutive negation forces $¬$ and $→$ to be given *genuinely different*
term formers — not, as here, the same two formers wearing two typing hats. A
second, independent obstacle (not formalized here) shows $⊥$ itself cannot
safely be an ordinary atomic type once negation is involutive: the same
`θ`-shaped counterexample goes through using only $¬$ and $⊥$, by
exploiting $⊥$'s dual role as "the type of a contradiction" and as "just
another atom."

= Plain λμ-calculus <sec-lmu>

Parigot's λμ-calculus already gives $→$ a classical, symmetric-*feeling*
computational reading, without touching negation at all — it is confluent and
strongly normalizing, and $⊥$ is present only as a bookkeeping convenience.
The idea: alongside ordinary ($λ$-)variables there are *$μ$-variables*, each
standing for a whole context (a "continuation"); a term can be *named* — handed
off to one of these continuations — and $μ$ is the binder that captures such a
named term back into an ordinary term.

Types use only atoms and $→$. Contexts come in two pieces, $Γ$ for
$λ$-variables and $Δ$ for $μ$-variables, the latter storing the *negative*
partner of each type ($α : ¬A$) purely as notation:
$ x:A ⊢ x:A quad quad (Γ\,x:A\;Δ ⊢ u:B) / (Γ\;Δ ⊢ λ x . u : A→B) quad quad (Γ_1\;Δ_1 ⊢ u:A→B quad Γ_2\;Δ_2 ⊢ v:A) / (Γ_1\,Γ_2\;Δ_1\,Δ_2 ⊢ (u)v:B) $
$ (Γ\;Δ\,α:¬A ⊢ u:⊥) / (Γ\;Δ ⊢ μ α . u : A) quad quad (Γ\;Δ ⊢ u:A) / (Γ\;Δ\,α:¬A ⊢ [α]u : ⊥) $
A named term $[α]u$ (`u` handed to continuation $α$) is not itself a term of
the calculus — it only ever occurs directly beneath a $μ$, so $μ α . [β] t$ is
really the *only* shape a $μ$-headed term can take. Reduction has an ordinary
$β$-rule and a genuinely new one:
$ "(R1)" quad (λ x . u) v ▷ u[v\/x] $
$ "(R2)" quad (μ α . u) v ▷ μ α' . u[[α'](w)v \/ [α]w] $
`(R2)` says: applying a $μ$-abstraction to an argument does not substitute
into a bound variable at all — it rewrites, throughout `u`, every named
subterm addressed to $α$, appending the argument $v$ to what gets sent, and
renaming the outer binder along the way. Simplification rules
$λ x . (u) x ▷ u$ and $μ α . [α] u ▷ u$ (each with the expected freshness side
condition) complete the system.

= Symmetric λμ-calculus <sec-symmetric>

To get an involutive negation without repeating §2's mistake, the paper reuses
λμ's own $μ$/named-term pair as the *computational content of negation
itself* — $¬$-introduction becomes $μ$, $¬$-elimination becomes naming. Two
simplifications follow from committing to this: the type grammar must be
restricted so $¬$ is a literal involution, and — "this drastic solution … should
better capture the essence of an involutive negation" — the two sorts of
variable collapse into one.

== Types and terms

$ A ::= P | ¬P | A → B | ¬(A→B) $
Negation is now a total, `rfl`-provable involution: it toggles the outermost
$¬$ if there is one, and adds one otherwise — there is no third case, so
$¬¬A = A$ holds by construction, not by quotienting.

Terms and named terms share one variable sort:
$ u ::= x | λ x . u | (t) u | μ x . [u] v $
with $[u]v$, as before, only ever appearing directly under a $μ$. Typing:
$ x:A ⊢ x:A quad quad (Γ\,x:A ⊢ u:B) / (Γ ⊢ λ x . u:A→B) quad quad (Γ_1 ⊢ u:A→B quad Γ_2 ⊢ v:A) / (Γ_1\,Γ_2 ⊢ (u)v:B) $
$ (Γ\,x:A ⊢ u:⊥) / (Γ ⊢ μ x . u : ¬A) quad quad (Γ_1 ⊢ u:¬A quad Γ_2 ⊢ v:A) / (Γ_1\,Γ_2 ⊢ [u]v:⊥) $
one shared context throughout, since there is only one sort of variable to
keep track of.

== Reduction, and where it stops being confluent

$ "(R1)" quad (λ x.u)v ▷ u[v\/x] $
$ "(R2)" quad (μ x.u)v ▷ μ x' . u[μ z . [x'](z)v \/ [x]z] $
$ "(R3)" quad [μ x.u]v ▷ u[v\/x] $
$ "(R4)" quad [u]μ x.v ▷ v[u\/x] $
`(R2)` is λμ's structural rule again, now applying a $μ$-*term* as if it were
a function — a "communication between $→$ and $¬$" with no counterpart in the
purely-negative calculus of §5. `(R3)`/`(R4)` are new: they treat the *same*
redex shape $μ x . u$ applied to, or naming, an argument as a plain
substitution instead — a direct "cut". Because $(μ x.u)v$ matches *both*
`(R2)`'s and (when it occurs as the channel of a named term) `(R3)`'s pattern,
the same program can compute in two genuinely different ways, and the calculus
is, by design, not confluent. Three simplification rules complete it,
$λ x.(u)x ▷ u$, $μ x.[x]u ▷ u$, $μ x.[u]x ▷ u$, each side-conditioned on the
eta-contracted variable not occurring free.

The formalization covers `(R1)`, `(R3)`, `(R4)` and all three simplification
rules with full subject reduction; `(R2)` is the one piece left for future
work, since it is also the one piece the paper's own headline theorem (§5
below) goes out of its way to avoid.

= The symmetric $λ$-calculus of Barbanera and Berardi <sec-source>

A second, independent classical calculus, built on $∧$/$∨$ instead of $→$, and
used purely as a *source* language to be translated into symmetric
λμ-calculus.
$ A ::= P | ¬P | A ∧ B | A ∨ B, quad quad ¬(A∧B) = ¬A ∨ ¬B, quad ¬(A∨B) = ¬A ∧ ¬B $
Terms and named terms ("cuts", $u * v$) again share one variable sort, the
only binder being $¬$-introduction:
$ x:A ⊢ x:A quad quad (Γ ⊢ u:A quad Δ ⊢ v:B) / (Γ\,Δ ⊢ ⟨u,v⟩:A∧B) quad quad (Γ ⊢ u_i:A_i) / (Γ ⊢ σ_i (u_i) : A_1 ∨ A_2) $
$ (Γ\,x:A ⊢ u:⊥) / (Γ ⊢ λ x.u:¬A) quad quad (Γ ⊢ u:¬A quad Δ ⊢ v:A) / (Γ\,Δ ⊢ u*v:⊥) $
and, unlike symmetric λμ-calculus, *every* reduction rule lives at the level
of named terms — there is no application former here at all to reduce
separately:
$ "(β)" quad λ x.u * v ▷ u[v\/x] quad quad quad "(β⊥)" quad u * λ x.v ▷ v[u\/x] $
$ "(π)" quad ⟨u_1,u_2⟩ * σ_i (v_i) ▷ u_i * v_i quad quad quad "(π⊥)" quad σ_i (v_i) * ⟨u_1,u_2⟩ ▷ v_i * u_i $
The paper notes this system, too, is non-confluent (from `(π)`/`(π⊥)`'s
overlapping pair/injection shapes) but strongly normalizing — properties cited
to Barbarena and Berardi's own papers rather than re-derived, here or in the
formalization. All four reduction rules and full subject reduction are
mechanized.

= Formalizing the calculi

The four systems above ($S_(→,¬,⊥)^*$, plain λμ, symmetric λμ, and
Barbanera–Berardi) correspond to four Lean 4 files, each following the same two
representational decisions.

== De Bruijn indices

Every calculus above manages contexts "as sets" — weakening and contraction are
silent conventions in the paper, needed only because named variables can clash.
Representing variables as de Bruijn indices instead, with a single context
list threaded through every premise, makes this bookkeeping disappear: nothing
extra needs to be proved, because nothing extra needed doing in the first
place. The price is that side conditions like "$x$ does not occur free in
$u$" for an $η$-rule need re-expressing — but for exactly this shape of
condition, stating the rule against $u$ shifted one level up (`shift 1 0 u`,
in the code) is provably no less general than the side-conditioned version:
every term satisfying the condition is uniquely such a shift.

== Terms and commands: a mutual pair, not a fused syntax

The paper's prose repeatedly compresses "$μ x . [u] v$ is a term" into what
reads like one constructor. It is not. Both λμ-calculus's `(R2)` and
symmetric λμ-calculus's `(R3)` reduce a redex of the very same shape,
$μ x. c$, but the first fires when it occurs as the head of an *application*
and the second when it occurs as the channel of a *named term* — the same
piece of syntax, reduced two different ways depending on which of two
positions it sits in. That distinction only exists at all if *term* and
*command* (named term) are genuinely different syntactic sorts, mutually
recursive with each other, rather than one production folded into the other.
Every calculus here is formalized that way — `Tm`/`Cmd` in the symmetric
systems, `Term`/`Cmd` in plain λμ-calculus — and it is this split, not a
stylistic preference, that is what makes the non-confluence remarks in §4 and
§5 expressible as a fact about *positions* at all.

== Subject reduction, and a tactic limitation it ran into

The correctness criterion pursued throughout was subject reduction: typing is
preserved by every mechanized reduction rule. For the two symmetric calculi
this is complete, built on a generalized substitution lemma (substituting at
an arbitrary context depth, with a matching weakening lemma for the "exact
hit" case). One implementation wrinkle is worth recording because it recurs
throughout: Lean 4's `induction` *tactic* refuses a mutually inductive family
outright ("consider using `cases`"), so every one of these proofs is instead
written as an explicit mutual pair of recursive functions, pattern-matching
the derivation directly. A second, related wrinkle: a typing rule whose
conclusion is a *compound* index (`¬A`, or `A ∧ B`) cannot be inverted by
matching a hypothesis that already carries that compound type — the fix used
throughout is to prove inversion against a *free* target type first, and relate
it to the specific compound shape only afterwards, by ordinary rewriting.

= What is proved where

#align(center)[
#table(
  columns: (auto, auto, auto, auto),
  align: (left, left, left, left),
  stroke: 0.5pt,
  inset: 6pt,
  table.header([*System*], [*Variable sorts*], [*Rules mechanized*], [*Main result*]),
  [$S_(→,¬,⊥)^*$], [one], [$β$ only], [Non-normalization + subject-reduction failure, both exhibited concretely],
  [Plain λμ-calculus], [two ($λ$, $μ$)], [`R1`, `R2`, `S1`, `S2`], [Worked reductions; subject reduction for `R1`; type preservation checked on the `R2` example],
  [Symmetric λμ-calculus], [one], [`R1`, `R3`, `R4`, `S1`–`S3` (`R2` deferred)], [Full subject reduction],
  [Barbanera–Berardi], [one], [`β`, `β⊥`, `π`, `π⊥`], [Full subject reduction],
)
]

= References

Parigot, M. *On the Computational Interpretation of Negation.* In P. Clote and
H. Schwichtenberg (eds.), CSL 2000, LNCS 1862, pp. 472–484. Springer, 2000.
