import LeanProjects.ARS.ARS

namespace LambdaPure

open Reduce
open scoped Reduce.Reduction.Notation

/-! ## Terms (de Bruijn) -/

inductive Term where
  | var : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
  deriving DecidableEq

open Term

/-! ## Pretty printing

Bound variables are named `x0, x1, …` by binder depth; a free index `k` under
`d` binders prints as `free_{k - d}`. -/

namespace Term

private def freshName (n : Nat) : String := s!"x{n}"

private def toStringAux : List String → Nat → Term → String
  | env, _, .var k =>
    match env[k]? with
    | some x => x
    | none   => s!"free_{k - env.length}"
  | env, next, .lam t =>
    let x := freshName next
    s!"(λ{x}. {toStringAux (x :: env) (next + 1) t})"
  | env, next, .app t u =>
    s!"({toStringAux env next t} {toStringAux env next u})"

def toString (t : Term) : String := toStringAux [] 0 t

end Term

instance : ToString Term := ⟨Term.toString⟩

/-! ## Shifting and substitution -/

/-- Shift free indices `≥ c` up by `d`. -/
def Term.shift (d : Nat) : Nat → Term → Term
  | c, .var n   => if n < c then .var n else .var (n + d)
  | c, .lam u   => .lam (Term.shift d (c + 1) u)
  | c, .app t u => .app (Term.shift d c t) (Term.shift d c u)

/-- `subst v n t`: under `n` binders, replace index `n` by `v` (shifted past
those binders) and lower every larger index by one, since the binder of `n`
is being removed. -/
def Term.subst (v : Term) : Nat → Term → Term
  | n, .var k =>
    if k < n then .var k
    else if k = n then Term.shift n 0 v
    else .var (k - 1)
  | n, .lam u   => .lam (Term.subst v (n + 1) u)
  | n, .app t u => .app (Term.subst v n t) (Term.subst v n u)

/-- `subst0 v u` is `u[v/x]`: substitute `v` for the outermost bound variable
of the body `u`. -/
def Term.subst0 (v u : Term) : Term := Term.subst v 0 u

@[simp] theorem Term.shift_zero : ∀ (c : Nat) (t : Term), Term.shift 0 c t = t
  | c, .var n   => by by_cases h : n < c <;> simp [Term.shift, h]
  | c, .lam u   => by simp [Term.shift, Term.shift_zero (c + 1) u]
  | c, .app t u => by simp [Term.shift, Term.shift_zero c t, Term.shift_zero c u]

/-- Substituting into a term that does not mention index `c` only undoes the
shift. This is the equation β needs when the argument is discarded, and η needs
to be sound. -/
@[simp] theorem Term.subst_shift (v : Term) :
    ∀ (c : Nat) (t : Term), Term.subst v c (Term.shift 1 c t) = t
  | c, .var n => by
    by_cases h : n < c
    · simp [Term.shift, Term.subst, h]
    · simp only [Term.shift, Term.subst, if_neg h]
      rw [if_neg (by omega), if_neg (by omega)]
      simp
  | c, .lam u   => by simp [Term.shift, Term.subst, Term.subst_shift v (c + 1) u]
  | c, .app t u => by
    simp [Term.shift, Term.subst, Term.subst_shift v c t, Term.subst_shift v c u]

/-- Replacing index `c` by itself after opening a gap above it is the identity.
This is the equation behind the second βη critical pair. -/
theorem Term.subst_var_shift :
    ∀ (c : Nat) (t : Term), Term.subst (var 0) c (Term.shift 1 (c + 1) t) = t
  | c, .var n => by
    by_cases h₁ : n < c + 1
    · by_cases h₂ : n < c
      · simp [Term.shift, Term.subst, h₁, h₂]
      · have : n = c := by omega
        subst this; simp [Term.shift, Term.subst]
    · simp only [Term.shift, Term.subst, if_neg h₁]
      rw [if_neg (by omega), if_neg (by omega)]
      simp
  | c, .lam u   => by simp [Term.shift, Term.subst, Term.subst_var_shift (c + 1) u]
  | c, .app t u => by
    simp [Term.shift, Term.subst, Term.subst_var_shift c t, Term.subst_var_shift c u]

theorem Term.shift_ne_var (t : Term) (c : Nat) : Term.shift 1 c t ≠ var c := by
  cases t with
  | var n => by_cases h : n < c <;> simp [Term.shift, h] <;> omega
  | lam u => simp [Term.shift]
  | app t u => simp [Term.shift]

/-! ## One-step β-rewrite -/
inductive Term.BetaRewrite : Rel Term
/-- `(λx. M) N ⟶ M[N/x]`. -/
| beta {M N : Term} : BetaRewrite (app (lam M) N) (Term.subst0 N M)
| abs {M M' : Term} : BetaRewrite M M' → BetaRewrite (lam M) (lam M')
| applyLeft {M M' N : Term} : BetaRewrite M M' → BetaRewrite (app M N) (app M' N)
| applyRight {M N' N : Term} : BetaRewrite N N' → BetaRewrite (app M N) (app M N')



def Term.BetaEqv := Reduce.ReflTransClo BetaRewrite



/-! ## One-step η-rewrite -/
inductive Term.EtaRewrite : Rel Term
| eta {M : Term} : Term.EtaRewrite (lam (app (Term.shift 1 0 M) (var 0))) M
| abs {M M' : Term} : EtaRewrite M M' → EtaRewrite (lam M) (lam M')
| applyLeft {M M' N : Term} : EtaRewrite M M' → EtaRewrite (app M N) (app M' N)
| applyRight {M N' N : Term} : EtaRewrite N N' → EtaRewrite (app M N) (app M N')


def Term.EtaEqv := Reduce.ReflTransClo EtaRewrite


/-! ## One-step βη-reduction -/

inductive Term.OneStep : Rel Term
| beta {M N : Term} : BetaRewrite M N → OneStep M N
| eta {M N : Term} : EtaRewrite M N → OneStep M N


def Term.Steps : Rel Term := Reduce.ReflTransClo OneStep

namespace Bool

def tTrue : Term := .lam (.lam (.var 1))
#eval tTrue
def tFalse : Term := .lam (.lam (.var 0))
#eval tFalse
def tAND : Term := .lam (.lam (.app (.app (.var 1) (.var 0)) tFalse))
#eval tAND

instance : Reduction Term := ⟨Term.BetaRewrite⟩
example : ((tAND.app tTrue).app tTrue) ⟶∗ tTrue := by
  simp [tAND, Reduction.Step]
  have t₁ := @Term.BetaRewrite.beta (((var 1).app (var 0)).app tFalse).lam tTrue
  have t₂ : (((((var 1).app (var 0)).app tFalse).lam.lam.app tTrue).app tTrue) ⟶
    (tTrue.app tTrue) := by
    apply Term.BetaRewrite.applyLeft

    sorry
  sorry
end Bool

namespace LocalConfluent
/- instance : Reduction Term := ⟨Term.BetaRewrite⟩



theorem loc' : BetaRewrite.LocallyConfluent := by
  simp [Rel.LocallyConfluent, Rel.Joinable]
  intro a b c hab hac
  induction hab generalizing c with
  | @beta M N =>
      cases hac
      · refine ⟨(N.subst0 M), ?_⟩
        grind [ReflTransClo]
      · rename_i P hMP
        cases hMP
        rename_i P hMP
        refine ⟨(N.subst0 M), ?_⟩
        constructor
        · grind [ReflTransClo]
        · have : ReflTransClo BetaRewrite (M.lam.app N) (N.subst0 M) := by
            apply @ReflTransClo.tail Term BetaRewrite (M.lam.app N) (M.lam.app N)
            apply ReflTransClo.refl
            apply BetaRewrite.beta

          sorry

      sorry


theorem loc'' : BetaRewrite.LocallyConfluent := by
  simp [Rel.LocallyConfluent, Rel.Joinable]
  intro a b c hab hac
  induction a


-- THIS IS NOT EASY
 -/
end LocalConfluent

/-! ## One-step β-rewrite -/
inductive Term.ParalellRewrite : Rel Term
| refl {x : Term} : ParalellRewrite x x
| applyParalell {P P' N N' : Term} :
    ParalellRewrite P P' → ParalellRewrite N N' → ParalellRewrite (app P N) (app P' N')
| abs {N N' : Term} : ParalellRewrite N N' → ParalellRewrite (lam N) (lam N')
| beta {Q Q' N N' : Term} : ParalellRewrite Q Q' → ParalellRewrite N N' → ParalellRewrite ((Q.lam).app N) (Term.subst0 N' Q')
| eta {P P' : Term} : ParalellRewrite P P' → ParalellRewrite (lam (app (Term.shift 1 0 P) (var 0))) P'

theorem beta_eta_implies_paralell : ∀ M M' : Term, M.OneStep M' → M.ParalellRewrite M' := by
  intro M M' hMM'
  induction hMM'
  · rename_i P Q hPQ'
    induction hPQ'
    · rename_i R S
      apply Term.ParalellRewrite.beta
      · exact Term.ParalellRewrite.refl
      · exact Term.ParalellRewrite.refl
    · rename_i M M' h hInd
      apply Term.ParalellRewrite.abs
      cases h <;> grind
    · grind [ParalellRewrite]
    · grind [ParalellRewrite]
  · rename_i M N h
    induction h <;> grind [ParalellRewrite]  -- grind OP

theorem paralell_implies_beta_eta : ∀ M M' : Term, M.ParalellRewrite M' → ReflTransClo OneStep M M' := by
  intro M M' h
  induction h
  · grind [ReflTransClo]
  --grind [ReflTransClo, ParalellRewrite, OneStep, BetaRewrite, EtaRewrite]
  · rename_i P P' N N' hPP' hNN' hIndPP' hIndNN'
    sorry
  · sorry
  · sorry
  · sorry

-- this is hard

def gg := (Term.lam ((var 0).app (var 0))).app (Term.lam ((var 0).app (var 0)))
#eval gg



theorem looptyloop : Term.BetaRewrite ((Term.lam ((var 0).app (var 0))).app (Term.lam ((var 0).app (var 0))))
  ((Term.lam ((var 0).app (var 0))).app (Term.lam ((var 0).app (var 0)))) := by
