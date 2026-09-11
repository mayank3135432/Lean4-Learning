# Plan: formalizing Parigot, "On the Computational Interpretation of Negation" (CSL 2000)

Source: `parigot2000.pdf` in this directory. Read in full (all 13 pages, cross-checked
against `pdftotext -layout` to resolve bracket/paren ambiguities in the reduction rules).

## What the paper actually contains

1. **§2** — typed λ-calculus `S→,¬,⊥`, extended with the classical rule `¬¬A ⊆ A` to get
   `S*→,¬,⊥`. Two counterexamples: **Prop. 1** (a typable, non-normalizing term
   `((θ)θ)θ`), and a second-order "correctness" failure (§2.2, needs System F — skip).
   §2.3 shows subject reduction fails outright even without going second-order.
   §2.4 (**Prop. 2**) shows the same normalization failure using only `¬,⊥` if `⊥` is
   kept as an atomic type.
2. **§3** — λμ-calculus (§3.1, two variable sorts, cited as already known/confluent/SN,
   not itself a target of new results here) extended with an *involutive* negation by
   reusing μ-abstraction/named-terms as the negation introduction/elimination. This is
   **symmetric λμ-calculus** (§3.2): one variable sort, types restricted to the 4-clause
   grammar `P | ¬P | A→B | ¬(A→B)` (so negation is a literal involution, not `=` up to
   anything), rules R1–R4 + simplifications S1–S3, and a remark that R2 vs R3 overlapping
   on the same redex shape makes the calculus **non-confluent by design**.
3. **§4** — Barbanera–Berardi's symmetric λ-calculus (§4.1, the "source" calculus, typed
   with `∧,∨,¬`), and a **translation `T`** into symmetric λμ-calculus (§4.2) that
   preserves types, commutes with substitution, and preserves reduction *without ever
   using rule R2* — the paper's headline result.

## Key design decisions (resolved by close reading + `pdftotext -layout`, not guesswork)

- **Variables: de Bruijn indices everywhere**, one `ℕ`-indexed sort per calculus. The
  paper's "contexts are considered as sets" bookkeeping for weakening/contraction is
  exactly what de Bruijn contexts (`List Ty`, shared across premises) give for free —
  no separate weakening/contraction lemmas needed, unlike a named-variable encoding.
- **§2's calculus is single-sorted** (`Tm := var | lam | app`, 3 constructors only).
  Negation reuses `λ`/application syntactically; only the *typing rules* differ
  (`Γ,x:A⊢u:⊥ ⟹ Γ⊢λx.u:¬A` alongside the usual `→`-intro on the same term shape, ditto
  for elimination giving `⊥` instead of `B`). `⊥` is an ordinary atomic type here — that's
  the whole point of the §2.4 counterexample.
- **§3.2 and §4.1 are each a *pair* of mutually recursive sorts**, `Tm`/`Cmd`, not one
  fused sort, despite the paper's prose bullet "`μx.[u]v` is a term" reading as if fused.
  This is forced by the reduction rules themselves — confirmed via raw text extraction
  (`pdftotext -f9 -l9 -layout`), which disambiguates brackets from parens where the
  vision-rendered page was ambiguous:
  ```
  (R1)  (λx.u)v   ▷ u[v/x]                              -- Tm → Tm
  (R2)  (μx.u)v   ▷ μx'.u[μz.[x'](z)v / [x]z]            -- Tm → Tm (structural subst.)
  (R3)  [μx.u]v   ▷ u[v/x]                               -- Cmd → Cmd
  (R4)  [u]μx.v   ▷ v[u/x]                               -- Cmd → Cmd
  ```
  R2 and R3 share the *same* underlying redex `μx.u` but R2 applies it (as a `Tm`, in
  application position) while R3 names it (as the channel of a `Cmd`) — that's the actual
  source of the claimed non-confluence, not a typo. So:
  - `SymLambdaMu.Tm := var n | lam Tm | app Tm Tm | mu Cmd`
  - `SymLambdaMu.Cmd := named Tm Tm`   (`[u]v`)
  - `SymLambda.Tm := var n | pair Tm Tm | inl Tm | inr Tm | lam Cmd`
  - `SymLambda.Cmd := cut Tm Tm`   (`u * v`)
- **Two substitution operations** are needed for symmetric λμ: ordinary capture-avoiding
  substitution (used by R1, R3, R4, S1–S3, and *all* of §4's β/β⊥/π/π⊥), and R2's
  "structural" substitution (rewrite every subcommand `[x]w` found in `u`, respecting
  rebinding of `x` by inner μ's, to `[x'](w)v`). R2 is **only** needed for the M6 stretch
  goal — the paper's own capstone theorem (§4) explicitly restricts to the R2-free
  fragment, so nothing else in the plan depends on getting R2 right.
- **Types**: encode each calculus's restricted grammar directly (not a general recursive
  type with a "smart" negation function), so `neg` is a total, provably-involutive
  pattern match (`neg_neg : neg (neg A) = A`, essentially `rfl`/`cases`) — matching the
  paper's own reason for restricting the grammar in the first place.

## Milestones

### M0 — Scaffolding
Add files under `LeanProjects/NegationInterpretations/`. Reuse `ReflTransGen`/`EqvGen`
from `LeanProjects/ARS/utils.lean` for reduction closures instead of redefining them.

### M1 — §2 warm-up: `S→,¬,⊥` and `S*→,¬,⊥` (cheap, do first, validates the toolchain)
File: `TypedLambda.lean`.
- `Ty := atom ℕ | neg Ty | arrow Ty Ty | bot`; `Tm := var ℕ | lam Tm | app Tm Tm`.
- `Typed : Ctx → Tm → Ty → Prop` with 5 constructors (var, →-intro, ¬-intro, →-elim,
  ¬-elim) for `S→,¬,⊥`, plus one more (`dneg : Typed Γ u (neg (neg A)) → Typed Γ u A`)
  for `S*→,¬,⊥`.
- Single-step reduction `Step` (β only, plus congruence closure).
- **Cheapest first result** (do this before anything else, end-to-end sanity check):
  §2.3's witness — `f:A→B, x:A ⊢ (λk.(k)f)x : B` in `S*`, one β-step to `(x)f`, and
  `(x)f` is *not* typable in that context (subject reduction fails). No induction, just
  concrete terms + an inversion argument.
- **Proposition 1**: `θ := λf.λx.(λk.(k)f)(f)x` (de Bruijn form), typable at `Cⁿ⁺²` for
  every `n`, and `((θ)θ)θ` non-normalizing because it 2-cycles: `θ ▷ θ₁ :=
  λf.λx.((f)x)f`, and `((θ₁)θ₁)θ₁` reduces in exactly two steps back to itself. Exhibit
  the cycle explicitly (`Step a b`, `Step b a`) — no general theory of non-termination
  needed, a 2-cycle already witnesses non-normalization.
- *Optional*: Proposition 2 (§2.4, `ξ`-term) — same shape, skip unless time allows.
- *Explicitly out of scope*: §2.2's Leivant/System-F correctness counterexample (would
  require standing up second-order polymorphic types for one illustrative example).

### M2 — plain λμ-calculus (§3.1) — optional, only needed for the M6 stretch goal
Two variable sorts, R1/R2/S1/S2 only. Skip by default; revisit only if pursuing R2 in M6.

### M3 — Symmetric λμ-calculus (§3.2) — the core target calculus, biggest lift
File: `SymLambdaMu.lean`.
- `Ty` (4-clause grammar) + involutive `neg`.
- Mutual `Tm`/`Cmd` (de Bruijn) as above.
- Mutual `Typed`/`CmdTyped` matching the four rules exactly (var, →-intro, →-elim,
  ¬-intro i.e. `mu`, ¬-elim i.e. `named`).
- Mutual capture-avoiding substitution + **the substitution lemma**
  (`Typed Γ u A → Typed (A::Γ) v B → Typed Γ (v.subst u) B`, and the `Cmd` analogue) —
  this is the single biggest proof-engineering task in the whole project; get the
  lift/subst machinery right once here since M4/M5 reuse the identical shape.
- Mutual small-step `Tm.Step`/`Cmd.Step` for **R1, R3, R4, S1–S3 only** (R2 deferred).
- **Subject reduction** for this fragment (mutual): `Typed Γ u A → Step u v → Typed Γ v A`.
- Check (don't force): whether this R2-free fragment is *already* confluent or not —
  the paper attributes non-confluence specifically to the R2/R3 overlap, so on this
  fragment confluence may well hold; report the finding either way rather than assuming
  the paper's non-confluence claim transfers to a fragment it wasn't stated for.

### M4 — Barbanera–Berardi symmetric λ-calculus (§4.1) — cheap once M3's technique exists
File: `SymLambda.lean`.
- `Ty := atom ℕ | negAtom ℕ | and Ty Ty | or Ty Ty`, involutive `neg` (4 equations, all
  `rfl`-level with this grammar).
- Mutual `Tm` (var/pair/inl/inr/lam) / `Cmd` (cut), 5 typing rules.
- Reduction: β, β⊥, π, π⊥ — all `Cmd → Cmd` (no `Tm`-level rule at all here, simpler
  than M3).
- Subject reduction, reusing M3's substitution-lemma pattern.
- Strong normalization / non-confluence for this calculus are cited to Barbanera–Berardi
  themselves — out of scope, just note it, no `sorry` placeholders.

### M5 — The translation theorem (§4.2) — capstone
File: `Translation.lean`.
- Mutual `T : SymLambda.Tm → SymLambdaMu.Tm`, `T : SymLambda.Cmd → SymLambdaMu.Cmd`,
  transcribing the paper's 6 clauses exactly:
  `T(x)=x`, `T⟨u,v⟩=μz.[(z)Tu]Tv`, `T(σ₁u)=λz.μd.[z]Tu`, `T(σ₂u)=λd.μz.[z]Tu`,
  `T(λx.c)=μx.T(c)`, `T(u*v)=[Tu]Tv`. Type-level translation: `A∨B ↦ ¬A→B`,
  `A∧B ↦ ¬(A→¬B)` (given explicitly in the paper).
- **Type preservation** (mutual induction on the derivation).
- **Substitution compatibility**: `T(u[v/x]) = T(u)[T(v)/x]` (mutual) — routine *because*
  M3's substitution machinery is already solid; this is where a shaky M3 would bite back.
- **Reduction preservation** — the paper spells out the exact R1/R3/R4-chain for `β`,
  `π` with `σ₁`, and `π` with `σ₂` (2–4 steps each) and says "the symmetric rules
  [`β⊥`, `π⊥`] are preserved in the same way" — so `β⊥`/`π⊥` need the analogous chain
  derived by the reader. State as
  `Cmd.Step c c' → ReflTransGen SymLambdaMu.Cmd.Step (T c) (T c')`
  (reusing `ReflTransGen` from `ARS/utils.lean`), proved by transcribing the paper's own
  displayed equations — this is mostly transcription risk, not discovery risk, which
  de-risks it relative to M3.
- Corollary, free from inspecting the proof term: the witnessing reduction sequence never
  invokes the R2 constructor (can be stated as "provable in the R2-free step relation" by
  construction, or just left as a remark).

### M6 — Stretch goals (only if M1–M5 land cleanly)
- Add R2 (structural substitution) to `SymLambdaMu.lean`; prove it matches the paper's
  description; exhibit the concrete **non-confluence** witness from the R2/R3 overlap on
  the same redex.
- Plain λμ-calculus (§3.1) as a formal home for the R2-restricted-to-λμ remark.
- §2.2's second-order Leivant counterexample (needs System F).

## Sequencing / rough effort

M1 (half day, validates everything) → M3 (biggest lift, dominated by the substitution
lemma) → M4 (cheap, reuses M3) → M5 (medium — mostly transcription given the paper spells
out every reduction step) → M2/M6 only with appetite left over.

## Next step

Start at M1 (§2.3's subject-reduction counterexample first, then Prop. 1) unless the
goal is specifically the §4 translation theorem, in which case go straight to M3's
`Ty`/`Tm`/`Cmd` definitions.
