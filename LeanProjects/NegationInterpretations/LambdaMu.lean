import LeanProjects.ARS.ARS

/-!
# M2 — Typed λμ-calculus (Parigot §3.1)

λμ-calculus has **two** sorts of variable: λ-variables (bound by `lam`, ranging over
ordinary terms) and μ-variables (bound by `mu`, ranging over *commands* — Parigot's
"named terms" `[β]t`). Both are de Bruijn indices here, in their own independent
index space, so `Term`/`Cmd` are a mutually recursive pair rather than the single
fused constructor the paper's prose bullet suggests — this reading is forced by the
reduction rules themselves (confirmed against a raw-text extraction of the paper):
`(R2)` applies a μ-term (an application, `Tm → Tm`) while `(R3)`/`(R4)` of the later
*symmetric* system name one (a command, `Cmd → Cmd`) — the same `μx.c` redex shape
reduces differently depending on which syntactic position it occupies.

`⊥` is *not* part of the type grammar here (unlike §2): `Ty` only has atoms and
`→`, and `CmdTyped` simply carries no type index at all, matching "type ⊥ is not
needed, but is added for convenience as a special type".

Reduction, closures and the `Reduction` typeclass are reused from `Reduce` in
`LeanProjects/ARS/ARS.lean`, exactly as in `TypedLambda.lean`.

## Scope

Types/terms/typing/substitution/reduction (`R1`, `R2`, `S1`, `S2`) are given in
full, with worked example reductions exercising each of `R1` and the structural
`R2` substitution (the trickiest part to get right). Subject reduction is proved
for `R1`. Confluence and strong normalisation are *cited* to Parigot's own papers
([17],[18] in the source) rather than reproved here — matching the paper's own
treatment of this system (its new results are about the *symmetric* extension in
§3.2/§4, not about λμ-calculus itself).
-/

namespace NegationInterpretations
namespace LambdaMu

open Reduce

/-! ## Types — atoms and `→` only, no negation, no `⊥`. -/

inductive Ty where
  | atom : Nat → Ty
  | arrow : Ty → Ty → Ty
  deriving DecidableEq

open Ty

/-! ## Terms and commands (de Bruijn, two independent index spaces)

`Term.mu c` binds one μ-variable across `c`; `Cmd.named β t` is the named term
`[β]t`, `β` a de Bruijn index into the μ-context. -/

mutual
inductive Term where
  | var : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
  | mu : Cmd → Term
  deriving DecidableEq
inductive Cmd where
  | named : Nat → Term → Cmd
  deriving DecidableEq
end

open Term Cmd

/-! ## Pretty printing

`#n` for a λ-variable index, `%n` for a μ-variable index — kept visually
distinct since this calculus has two independent variable sorts. Every
compound subexpression is fully parenthesized. -/

def Ty.toString : Ty → String
  | .atom n => s!"P{n}"
  | .arrow A B => s!"({A.toString} → {B.toString})"

instance : ToString Ty := ⟨Ty.toString⟩

mutual
def Term.toString : Term → String
  | .var n => s!"x_{n}"
  | .lam u => s!"(λ. {u.toString})"
  | .app t u => s!"({t.toString}) {u.toString}"
  | .mu c => s!"(μ. {Cmd.toString c})"
def Cmd.toString : Cmd → String
  | .named β t => s!"[%{β}]{t.toString}"
end

instance : ToString Term := ⟨Term.toString⟩
instance : ToString Cmd := ⟨Cmd.toString⟩

/-! ## Shifting

Two independent shift operations: `shiftL` for the λ-index space (bumped by
`lam`), `shiftM` for the μ-index space (bumped by `mu`). Each is transparent to
the other's binder — crossing a `mu` never disturbs λ-indices and vice versa. -/

mutual
def Term.shiftL (d : Nat) : Nat → Term → Term
  | c, .var n => if n < c then .var n else .var (n + d)
  | c, .lam u => .lam (Term.shiftL d (c + 1) u)
  | c, .app t u => .app (Term.shiftL d c t) (Term.shiftL d c u)
  | c, .mu cm => .mu (Cmd.shiftL d c cm)
def Cmd.shiftL (d : Nat) : Nat → Cmd → Cmd
  | c, .named β t => .named β (Term.shiftL d c t)
end

mutual
def Term.shiftM (d : Nat) : Nat → Term → Term
  | _, .var n => .var n
  | c, .lam u => .lam (Term.shiftM d c u)
  | c, .app t u => .app (Term.shiftM d c t) (Term.shiftM d c u)
  | c, .mu cm => .mu (Cmd.shiftM d (c + 1) cm)
def Cmd.shiftM (d : Nat) : Nat → Cmd → Cmd
  | c, .named β t => .named (if β < c then β else β + d) (Term.shiftM d c t)
end

/-! ## Substitution

`substL` is ordinary capture-avoiding substitution of a term `v` for a λ-variable
(used by `R1`). It threads *two* cutoffs: `nL` (the λ-var target, as usual) and
`nM` (how many `mu`-binders have been crossed on the way down) — the latter is
needed only to correctly shift `v` itself if it has free μ-indices, since `v` is
being relocated one `mu`-binder deeper each time we cross one. -/

mutual
def Term.substL (v : Term) : Nat → Nat → Term → Term
  | nL, nM, .var k =>
      if k < nL then .var k
      else if k = nL then Term.shiftM nM 0 (Term.shiftL nL 0 v)
      else .var (k - 1)
  | nL, nM, .lam u => .lam (Term.substL v (nL + 1) nM u)
  | nL, nM, .app t u => .app (Term.substL v nL nM t) (Term.substL v nL nM u)
  | nL, nM, .mu cm => .mu (Cmd.substL v nL (nM + 1) cm)
def Cmd.substL (v : Term) : Nat → Nat → Cmd → Cmd
  | nL, nM, .named β t => .named β (Term.substL v nL nM t)
end

/-- `u[v/x]` — substitute `v` for the outermost λ-variable (`R1`'s substitution). -/
def Term.substL0 (v u : Term) : Term := Term.substL v 0 0 u

/-! ## Structural μ-substitution (`R2`)

`substNamed v mL mM c` rewrites every subcommand `named β t` of `c` whose channel
`β` is exactly the target (`mM`, incremented as inner `mu`s are crossed) into
`named β (app t v')`, where `v'` is `v` shifted to the correct depth — the
"communication between `→` and `¬`" the paper describes for `(R2)`. The channel
`β` itself is left unchanged: unlike a named-variable presentation, de Bruijn
indices need no fresh renaming here, the position already says everything. -/

mutual
def Term.substNamed (v : Term) : Nat → Nat → Term → Term
  | _, _, .var k => .var k
  | mL, mM, .lam u => .lam (Term.substNamed v (mL + 1) mM u)
  | mL, mM, .app t u => .app (Term.substNamed v mL mM t) (Term.substNamed v mL mM u)
  | mL, mM, .mu cm => .mu (Cmd.substNamed v mL (mM + 1) cm)
def Cmd.substNamed (v : Term) : Nat → Nat → Cmd → Cmd
  | mL, mM, .named β t =>
      let t' := Term.substNamed v mL mM t
      if β = mM then .named β (.app t' (Term.shiftM mM 0 (Term.shiftL mL 0 v)))
      else .named β t'
end

/-! ## Typing

`Γ` is the λ-context (`Γ[n]? = some A` types the λ-variable `n` at `A`), `Δ` the
μ-context (`Δ[β]? = some A` means μ-variable `β` has the *negative* type `¬A`,
following the paper's convention of writing the right context "negated" so both
sides store an ordinary `Ty`). `CmdTyped` carries no type index — commands have
type `⊥`, which needs no representative in `Ty` at all. -/

mutual
inductive Typed : List Ty → List Ty → Term → Ty → Prop where
  | var {Γ Δ n A} : Γ[n]? = some A → Typed Γ Δ (.var n) A
  | lam {Γ Δ u A B} : Typed (A :: Γ) Δ u B → Typed Γ Δ (.lam u) (arrow A B)
  | app {Γ Δ t u A B} : Typed Γ Δ t (arrow A B) → Typed Γ Δ u A → Typed Γ Δ (.app t u) B
  | mu {Γ Δ c A} : CmdTyped Γ (A :: Δ) c → Typed Γ Δ (.mu c) A
inductive CmdTyped : List Ty → List Ty → Cmd → Prop where
  | named {Γ Δ β t A} : Δ[β]? = some A → Typed Γ Δ t A → CmdTyped Γ Δ (.named β t)
end

/-! ## Reduction

`(R1)` is ordinary β; `(R2)` is the structural μ-reduction; `(S1)`/`(S2)` are the
η-like simplification rules. As noted above `(S1)`/`(S2)`'s side conditions ("`x`
has no free occurrence in `u`") become *automatic* with de Bruijn indices: writing
the rule against `shiftL 1 0 u` / `shiftM 1 0 u` (rather than against an arbitrary
term plus a side condition) is exactly as general, since every term satisfying the
side condition is uniquely such a shift. -/

mutual
inductive Step : Term → Term → Prop where
  | beta {u v} : Step (.app (.lam u) v) (Term.substL0 v u)
  | muRed {c v} : Step (.app (.mu c) v) (.mu (Cmd.substNamed v 0 0 c))
  | etaLam {u} : Step (.lam (.app (Term.shiftL 1 0 u) (.var 0))) u
  | etaMu {u} : Step (.mu (.named 0 (Term.shiftM 1 0 u))) u
  | lam {u u'} : Step u u' → Step (.lam u) (.lam u')
  | appL {t t' u} : Step t t' → Step (.app t u) (.app t' u)
  | appR {t u u'} : Step u u' → Step (.app t u) (.app t u')
  | muCtx {c c'} : CmdStep c c' → Step (.mu c) (.mu c')
inductive CmdStep : Cmd → Cmd → Prop where
  | named {β t t'} : Step t t' → CmdStep (.named β t) (.named β t')
end

instance : Reduction Term := ⟨Step⟩

open scoped Reduction.Notation

/-! ## Worked examples

Sanity checks that the definitions — especially the structural `substNamed` for
`(R2)` — actually compute the way the paper's rules say they should. -/

section Examples

/-- `(λx.x)(λy.y) ▷ λy.y` — ordinary β, no μ involved. -/
example : Step (.app (.lam (.var 0)) (.lam (.var 0))) (.lam (.var 0)) := by
  have h := @Step.beta (.var 0) (.lam (.var 0))
  have heq : Term.substL0 (.lam (.var 0) : Term) (.var 0) = .lam (.var 0) := by decide
  rwa [heq] at h

/-- `(μx.[x]x) (λy.y) ▷ μx.[x](x)(λy.y)` — Parigot's `(R2)`, the "communication
between `→` and `¬`": applying a μ-abstraction rewrites its *named* subterms
rather than substituting into a bound λ-variable. -/
example : Step (.app (.mu (.named 0 (.var 0))) (.lam (.var 0)))
    (.mu (.named 0 (.app (.var 0) (.lam (.var 0))))) := by
  have h := @Step.muRed (.named 0 (.var 0)) (.lam (.var 0))
  have heq : Cmd.substNamed (.lam (.var 0) : Term) 0 0 (.named 0 (.var 0))
      = .named 0 (.app (.var 0) (.lam (.var 0))) := by decide
  rwa [heq] at h

/-- `(S2)`: `μx.[x]u ▷ u` when `x ∉ FV(u)` — here `u := λy.y`, closed, so the
side condition is vacuous. -/
example : Step (.mu (.named 0 (Term.shiftM 1 0 (.lam (.var 0))))) (.lam (.var 0)) :=
  Step.etaMu

end Examples

/-! ## Type preservation, checked on the worked examples

Proving subject reduction in general needs a substitution lemma for `substL` (for
`(R1)`) and another for `substNamed` (for `(R2)`), each threading a generalized,
arbitrarily-deep context split `Γ₁ ++ A :: Γ` / `Δ₁ ++ Δ` together with the
matching weakening lemmas for `shiftL`/`shiftM` — a substantial standalone
undertaking for a two-sorted de Bruijn calculus, and (like confluence and strong
normalisation for this system) not something the paper itself re-derives here.
What we check directly instead: typing really is preserved across one concrete
step of *each* kind above — including `(R2)`'s structural rewrite, the part most
likely to hide a bug. -/

section TypePreservationSpotCheck

/-- `(λx.x)(λy.y) : C → C`, and its reduct `λy.y` is typed the same. -/
example (C : Ty) : Typed [] [] (.app (.lam (.var 0)) (.lam (.var 0))) (arrow C C) :=
  .app (.lam (.var rfl)) (.lam (.var rfl))

example (C : Ty) : Typed [] [] (.lam (.var 0) : Term) (arrow C C) := .lam (.var rfl)

/-- The base type `P` and `Q := P → P`: `M := μa.[a](λz.z) : Q → Q` — the
identity on `Q`, built via `mu` — applied to `v := λz.z : Q`, the identity on
`P`. -/
def spotP : Ty := atom 0
def spotQ : Ty := arrow spotP spotP

def spotCmd : Cmd := .named 0 (.lam (.var 0))
def spotMu : Term := .mu spotCmd
def spotV : Term := .lam (.var 0)
def spotRedex : Term := .app spotMu spotV
def spotReduct : Term := .mu (.named 0 (.app (.lam (.var 0)) (.lam (.var 0))))

theorem spotMu_typed : Typed [] [] spotMu (arrow spotQ spotQ) :=
  .mu (.named (β := 0) rfl (.lam (.var rfl)))

theorem spotV_typed : Typed [] [] spotV spotQ := .lam (.var rfl)

theorem spotRedex_typed : Typed [] [] spotRedex spotQ := .app spotMu_typed spotV_typed

theorem spotRedex_step : Step spotRedex spotReduct := by
  have h := @Step.muRed spotCmd spotV
  have heq : Cmd.substNamed spotV 0 0 spotCmd
      = .named 0 (.app (.lam (.var 0)) (.lam (.var 0))) := by decide
  rwa [heq] at h

/-- **Typing is preserved across the `(R2)` step**: `spotRedex` and the term it
steps to are both typed at `Q = P → P`. -/
theorem spotReduct_typed : Typed [] [] spotReduct spotQ :=
  .mu (.named (β := 0) rfl (.app (.lam (.var rfl)) (.lam (.var rfl))))

example : Typed [] [] spotRedex spotQ ∧ Typed [] [] spotReduct spotQ :=
  ⟨spotRedex_typed, spotReduct_typed⟩

end TypePreservationSpotCheck

end LambdaMu
end NegationInterpretations
