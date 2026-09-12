import LeanProjects.ARS.ARS

/-!
# M1 — Typed λ-calculus with an involutive negation (Parigot §2)

Formalizes `S*→,¬,⊥`: typed λ-calculus (`S→,¬,⊥`) extended with the classical rule
`¬¬A ⊆ A`. Two results from the paper:

* §2.3 — subject reduction fails: a term typable in a context can reduce to a term
  *not* typable in the same context.
* §2.1, Proposition 1 — the term `θ = λf.λx.(λk.(k)f)(f)x` is typable at arbitrarily
  large types `C^{n+2}`, yet `((θ)θ)θ` is not normalizable: it reduces (in three
  steps, one per occurrence of `θ`) into a term that 2-cycles under reduction.

Variables are de Bruijn indices, so weakening/contraction (which the paper manages
by treating contexts as sets) come for free from sharing one context list across
every premise — no separate structural lemmas are needed.
courses
Reduction closures, `NormalForm`, `SN` etc. are all reused from `Reduce` in
`LeanProjects/ARS/ARS.lean` via the `Reduction` typeclass, rather than redefined.
-/

namespace NegationInterpretations
namespace TypedLambda

open Reduce

/-! ## Types

`⊥` is an ordinary atomic-looking type here (constructor `bot`) — that is exactly
what §2.4 blames for breaking normalisation once `⊥` is also used as a genuine
atomic type; §3 will exclude it from the type grammar instead. -/

inductive Ty where
  | atom : Nat → Ty
  | neg : Ty → Ty
  | arrow : Ty → Ty → Ty
  | bot : Ty
  deriving DecidableEq

open Ty

/-! ## Terms (de Bruijn) and capture-avoiding substitution

Negation reuses the *same* term formers as implication (`lam`/`app`): the paper's
`¬`-intro and `¬`-elim rules assign a different type to the very same term shape as
`→`-intro/elim, they do not introduce new syntax. -/

inductive Term where
  | var : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
  deriving DecidableEq

open Term

/-! ## Pretty printing

De Bruijn indices are rendered `x_n`; every compound subexpression is fully
parenthesized (no precedence tracking) so the output is unambiguous. -/

def Ty.toString : Ty → String
  | .atom n => s!"P{n}"
  | .neg A => s!"¬{A.toString}"
  | .arrow A B => s!"({A.toString} → {B.toString})"
  | .bot => "⊥"

instance : ToString Ty := ⟨Ty.toString⟩

def Term.toString : Term → String
  | .var n => s!"x_{n}"
  | .lam u => s!"(λ. {u.toString})"
  | .app t u => s!"({t.toString}) {u.toString}"

instance : ToString Term := ⟨Term.toString⟩

/-- Shift free indices `≥ c` up by `d`. -/
def Term.shift (d : Nat) : Nat → Term → Term
  | c, .var n => if n < c then .var n else .var (n + d)
  | c, .lam u => .lam (shift d (c + 1) u)
  | c, .app t u => .app (shift d c t) (shift d c u)

/-- Substitute `v` for de Bruijn index `n`, adjusting indices as binders are
crossed (standard cutoff-based de Bruijn substitution). -/
def Term.subst (v : Term) : Nat → Term → Term
  | n, .var k =>
      if k < n then .var k
      else if k = n then Term.shift n 0 v
      else .var (k - 1)
  | n, .lam u => .lam (subst v (n + 1) u)
  | n, .app t u => .app (subst v n t) (subst v n u)

/-- Substitute `v` for the outermost bound variable — the operation `u[v/x]`. -/
def Term.subst0 (v u : Term) : Term := Term.subst v 0 u

/-! ## Typing — this is `S*→,¬,⊥`: `S→,¬,⊥` plus the classical rule `¬¬A ⊆ A`

`Ctx` is a single shared list of types threaded through every premise, so the
paper's "contexts are considered as sets" convention (implicit weakening and
contraction) is automatic rather than a separate lemma. -/

abbrev Ctx := List Ty

inductive Typed : Ctx → Term → Ty → Prop where
  | var {Γ n A} : Γ[n]? = some A → Typed Γ (.var n) A
  | arrowIntro {Γ u A B} : Typed (A :: Γ) u B → Typed Γ (.lam u) (.arrow A B)
  | negIntro {Γ u A} : Typed (A :: Γ) u .bot → Typed Γ (.lam u) (.neg A)
  | arrowElim {Γ t u A B} : Typed Γ t (.arrow A B) → Typed Γ u A → Typed Γ (.app t u) B
  | negElim {Γ t u A} : Typed Γ t (.neg A) → Typed Γ u A → Typed Γ (.app t u) .bot
  | dneg {Γ u A} : Typed Γ u (.neg (.neg A)) → Typed Γ u A

/-! ## Reduction Relation -/

inductive Step : Term → Term → Prop where
  | beta {u v} : Step (.app (.lam u) v) (Term.subst0 v u)
  | lam {u u'} : Step u u' → Step (.lam u) (.lam u')
  | appL {t t' u} : Step t t' → Step (.app t u) (.app t' u)
  | appR {t u u'} : Step u u' → Step (.app t u) (.app t u')

instance : Reduction Term := ⟨Step⟩

open scoped Reduction.Notation

/-! ### Variable inversion, up to iterated double-negation

Because `dneg` can be chained arbitrarily (`Typed Γ u A` may come from
`Typed Γ u (¬¬A)`, which itself may come from `Typed Γ u ¬¬¬¬A`, …), a variable is
not simply typable at *exactly* its context type — only at that type up to some
number of `¬¬`-collapses. `nn k A` is `A` prefixed with `k` such pairs. -/

def nn : Nat → Ty → Ty
  | 0, A => A
  | k + 1, A => neg (neg (nn k A))

theorem nn_succ_comm (k : Nat) (A : Ty) : nn (k + 1) A = nn k (neg (neg A)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change neg (neg (nn (k + 1) A)) = neg (neg (nn k (neg (neg A))))
    rw [ih]

theorem var_inv : ∀ {Γ n T}, Typed Γ (.var n) T → ∃ k, Γ[n]? = some (nn k T) := by
  have key : ∀ {Γ t T}, Typed Γ t T → ∀ n, t = .var n → ∃ k, Γ[n]? = some (nn k T) := by
    intro Γ t T h
    induction h with
    | var hget => intro n heq; cases heq; exact ⟨0, hget⟩
    | arrowIntro _ _ => intro n heq; cases heq
    | negIntro _ _ => intro n heq; cases heq
    | arrowElim _ _ _ _ => intro n heq; cases heq
    | negElim _ _ _ _ => intro n heq; cases heq
    | dneg _ ih =>
      intro n heq
      obtain ⟨k, hk⟩ := ih n heq
      exact ⟨k + 1, by rw [nn_succ_comm]; exact hk⟩
  intro Γ n T h
  exact key h n rfl

/-- If a variable's context type doesn't start with `¬`, that is the *only* type it
can be typed at — `dneg`-chains can't reach any other type. -/
theorem var_type_of_not_neg {Γ n T S} (h : Typed Γ (.var n) T) (hΓ : Γ[n]? = some S)
    (hS : ∀ X, S ≠ neg X) : T = S := by
  obtain ⟨k, hk⟩ := var_inv h
  rw [hΓ] at hk
  have hk' : nn k T = S := (Option.some.injEq _ _).mp hk.symm
  cases k with
  | zero => exact hk'
  | succ k => exact absurd hk' (by simp only [nn]; exact fun heq => hS _ heq.symm)

/-! ## §2.3 — subject reduction fails

`f:A→B, x:A ⊢ (λk.(k)f)x : B` in `S*→,¬,⊥` (via the classical rule), but the term
reduces to `(x)f`, which is not typable in the same context at *any* type: `x`'s
only possible type is the atom `A`, which can never be an arrow or a negation. -/

section SubjectReductionFails

/-- `f : A → B, x : A` (index 0 is `x`, index 1 is `f`). -/
def ctx23 : Ctx := [atom 0, arrow (atom 0) (atom 1)]

/-- `(λk.(k)f)x`, i.e. `app (lam (app (var 0) (var 2))) (var 0)`. -/
def term23 : Term := .app (.lam (.app (.var 0) (.var 2))) (.var 0)

/-- `(x)f`, the one-step reduct of `term23`. -/
def reduct23 : Term := .app (.var 0) (.var 1)

#eval term23.toString

theorem term23_step : Step term23 reduct23 := by
  have h := @Step.beta (.app (.var 0) (.var 2)) (.var 0)
  have heq : Term.subst0 (.var 0 : Term) (.app (.var 0) (.var 2)) = reduct23 := by decide
  rwa [heq] at h

/-- `f:A→B, x:A ⊢ (λk.(k)f)x : B` — using `¬¬A ⊆ A` to type `λk.(k)f : A → B`. -/
theorem term23_typed : Typed ctx23 term23 (atom 1) := by
  have hk : Typed (neg (arrow (atom 0) (atom 1)) :: ctx23) (.var 0)
      (neg (arrow (atom 0) (atom 1))) := .var rfl
  have hf : Typed (neg (arrow (atom 0) (atom 1)) :: ctx23) (.var 2) (arrow (atom 0) (atom 1)) :=
    .var rfl
  have hbot : Typed (neg (arrow (atom 0) (atom 1)) :: ctx23) (.app (.var 0) (.var 2)) .bot :=
    .negElim hk hf
  have hlam : Typed ctx23 (.lam (.app (.var 0) (.var 2)))
      (neg (neg (arrow (atom 0) (atom 1)))) := .negIntro hbot
  have hlam' : Typed ctx23 (.lam (.app (.var 0) (.var 2))) (arrow (atom 0) (atom 1)) :=
    .dneg hlam
  have hx : Typed ctx23 (.var 0) (atom 0) := .var rfl
  exact .arrowElim hlam' hx

/-- `(x)f` is not typable at any type in the very same context — subject reduction
fails: typing in `S*→,¬,⊥` is not preserved under reduction. -/
theorem reduct23_not_typed : ¬ ∃ B, Typed ctx23 reduct23 B := by
  have hΓ0 : ctx23[0]? = some (atom 0) := by decide
  have key : ∀ {Γ t B}, Typed Γ t B → Γ = ctx23 → t = reduct23 → False := by
    intro Γ t B h
    induction h with
    | var _ => intro _ ht; cases ht
    | arrowIntro _ _ => intro _ ht; cases ht
    | negIntro _ _ => intro _ ht; cases ht
    | arrowElim h1 _ _ _ =>
      intro hΓ ht
      cases ht
      subst hΓ
      exact Ty.noConfusion (var_type_of_not_neg h1 hΓ0 (fun _ h => Ty.noConfusion h))
    | negElim h1 _ _ _ =>
      intro hΓ ht
      cases ht
      subst hΓ
      exact Ty.noConfusion (var_type_of_not_neg h1 hΓ0 (fun _ h => Ty.noConfusion h))
    | dneg _ ih => intro hΓ ht; exact ih hΓ ht
  rintro ⟨B, h⟩
  exact key h rfl rfl

end SubjectReductionFails

/-! ## Proposition 1 — `θ` typable at arbitrarily large types, `((θ)θ)θ` non-normalizing -/

section Prop1

/-- `θ = λf.λx.(λk.(k)f)(f)x`. -/
def θ : Term := .lam (.lam (.app (.lam (.app (.var 0) (.var 2))) (.app (.var 1) (.var 0))))

/-- The one-step reduct of `θ`: `θ₁ = λf.λx.((f)x)f`. -/
def θ₁ : Term := .lam (.lam (.app (.app (.var 1) (.var 0)) (.var 1)))

theorem θ_step : Step θ θ₁ := by
  refine Step.lam (Step.lam ?_)
  have h := @Step.beta (.app (.var 0) (.var 2)) (.app (.var 1) (.var 0))
  have heq : Term.subst0 (.app (.var 1) (.var 0) : Term) (.app (.var 0) (.var 2))
      = .app (.app (.var 1) (.var 0)) (.var 1) := by decide
  rwa [heq] at h

/-- `C^k` for a fixed base type `C`: `C^0 = C`, `C^{k+1} = C^k → C^k`. -/
def pw (C : Ty) : Nat → Ty
  | 0 => C
  | k + 1 => arrow (pw C k) (pw C k)

/-- `θ` is typable at `C^{k+2}` for *every* `k` (Parigot's `C^{n+2}`, `n ≥ 1` here
generalized to all `k`, matching the paper's derivation shape exactly — it is
parametric in the type, not an induction on `k`). -/
theorem θ_typed (C : Ty) (k : Nat) : Typed [] θ (pw C (k + 2)) := by
  let A := pw C k
  let B := pw C (k + 1)
  have hBA : B = arrow A A := rfl
  -- k : ¬B, x : A, f : B  ⊢  (k)f : ⊥
  have hk : Typed (neg B :: A :: [B]) (.var 0) (neg B) := .var rfl
  have hf : Typed (neg B :: A :: [B]) (.var 2) B := .var rfl
  have hbot : Typed (neg B :: A :: [B]) (.app (.var 0) (.var 2)) .bot := .negElim hk hf
  -- x : A, f : B  ⊢  λk.(k)f : B   (via ¬¬B ⊆ B)
  have hlam : Typed (A :: [B]) (.lam (.app (.var 0) (.var 2))) (neg (neg B)) := .negIntro hbot
  have hlamB : Typed (A :: [B]) (.lam (.app (.var 0) (.var 2))) B := .dneg hlam
  have hlamAA : Typed (A :: [B]) (.lam (.app (.var 0) (.var 2))) (arrow A A) := hBA ▸ hlamB
  -- x : A, f : B  ⊢  (f)x : A
  have hx : Typed (A :: [B]) (.var 0) A := .var rfl
  have hfarg : Typed (A :: [B]) (.var 1) B := .var rfl
  have hfargAA : Typed (A :: [B]) (.var 1) (arrow A A) := hBA ▸ hfarg
  have harg : Typed (A :: [B]) (.app (.var 1) (.var 0)) A := .arrowElim hfargAA hx
  -- x : A, f : B  ⊢  (λk.(k)f)(f)x : A
  have happ : Typed (A :: [B])
      (.app (.lam (.app (.var 0) (.var 2))) (.app (.var 1) (.var 0))) A :=
    .arrowElim hlamAA harg
  -- f : B  ⊢  λx.(λk.(k)f)(f)x : B
  have hinner : Typed [B]
      (.lam (.app (.lam (.app (.var 0) (.var 2))) (.app (.var 1) (.var 0)))) (arrow A A) :=
    .arrowIntro happ
  have hinnerB : Typed [B]
      (.lam (.app (.lam (.app (.var 0) (.var 2))) (.app (.var 1) (.var 0)))) B :=
    hBA ▸ hinner
  -- ⊢ θ : B → B = C^{k+2}
  exact .arrowIntro hinnerB

/-- `((θ)θ)θ`. -/
def θ3 : Term := .app (.app θ θ) θ

/-- `((θ)θ)θ` is typable, matching Proposition 1's `⊢ ((θ)θ)θ : C^{n+2}` (with
`n := m + 1 ≥ 1`, as required by the paper's proof: `θ`'s three occurrences are
typed at `C^{n+4}`, `C^{n+3}`, `C^{n+2}` respectively). -/
theorem θ3_typed (C : Ty) (m : Nat) : Typed [] θ3 (pw C (m + 2)) := by
  have h1 : Typed [] θ (pw C (m + 4)) := θ_typed C (m + 2)
  have h2 : Typed [] θ (pw C (m + 3)) := θ_typed C (m + 1)
  have h3 : Typed [] θ (pw C (m + 2)) := θ_typed C m
  have hinner : Typed [] (.app θ θ) (pw C (m + 3)) := .arrowElim h1 h2
  exact .arrowElim hinner h3

/-- `((θ₁)θ₁)θ₁`, the term the reduction of `((θ)θ)θ` collapses into. -/
def t1 : Term := .app (.app θ₁ θ₁) θ₁

/-- The midpoint of the 2-cycle: `λx.((θ₁)x)θ₁`. -/
def t2 : Term := .app (.lam (.app (.app θ₁ (.var 0)) θ₁)) θ₁

theorem t1_to_t2 : Step t1 t2 := by
  refine Step.appL ?_
  have h := @Step.beta (.lam (.app (.app (.var 1) (.var 0)) (.var 1))) θ₁
  have heq : Term.subst0 (θ₁ : Term) (.lam (.app (.app (.var 1) (.var 0)) (.var 1)))
      = .lam (.app (.app θ₁ (.var 0)) θ₁) := by decide
  rwa [heq] at h

theorem t2_to_t1 : Step t2 t1 := by
  have h := @Step.beta (.app (.app θ₁ (.var 0)) θ₁) θ₁
  have heq : Term.subst0 (θ₁ : Term) (.app (.app θ₁ (.var 0)) θ₁) = .app (.app θ₁ θ₁) θ₁ := by
    decide
  rwa [heq] at h

/-- `t1` sits on a 2-cycle, so it (and hence `((θ)θ)θ`) is not strongly normalizing. -/
theorem t1_not_SN : ¬ Rel.SN Step t1 := by
  intro hsn
  have key : ∀ t, Rel.SN Step t → t = t1 ∨ t = t2 → False := by
    intro t ht
    induction ht with
    | intro t _ ih =>
      rintro (rfl | rfl)
      · exact ih t2 t1_to_t2 (.inr rfl)
      · exact ih t1 t2_to_t1 (.inl rfl)
  exact key t1 hsn (.inl rfl)

/-- Reducing each of the three occurrences of `θ` in `((θ)θ)θ` to `θ₁` in turn. -/
theorem θ3_step1 : Step θ3 (.app (.app θ₁ θ) θ) := Step.appL (Step.appL θ_step)
theorem θ3_step2 : Step (.app (.app θ₁ θ) θ) (.app (.app θ₁ θ₁) θ) := Step.appL (Step.appR θ_step)
theorem θ3_step3 : Step (.app (.app θ₁ θ₁) θ) t1 := Step.appR θ_step

/-- **Proposition 1.** `((θ)θ)θ` is typable in `S*→,¬,⊥` (at every `C^{n+2}`), yet
is not strongly normalizing. -/
theorem θ3_not_SN : ¬ Rel.SN Step θ3 := by
  intro hsn
  exact t1_not_SN (((hsn.inv θ3_step1).inv θ3_step2).inv θ3_step3)

end Prop1

end TypedLambda
end NegationInterpretations
