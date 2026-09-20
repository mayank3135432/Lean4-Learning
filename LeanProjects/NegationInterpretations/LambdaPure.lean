import LeanProjects.ARS.ARS
inductive Term where
|   var : Nat → Term
|   lam : Term → Term
|   app : Term → Term → Term


namespace Term

private def freshName (n : Nat) : String :=
  s!"x{n}"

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

def toString (t : Term) : String :=
  toStringAux [] 0 t

instance : ToString Term := ⟨toString⟩

end Term
instance : ToString Term := ⟨Term.toString⟩

/-- Shift free indices `≥ c` up by `d`. -/
def Term.shift (d : Nat) : Nat → Term → Term
|   c, .var n => if n < c then .var n else .var (n + d)
|   c, .lam u => .lam (shift d (c + 1) u)
|   c, .app t u => .app (shift d c t) (shift d c u)


def Term.subst (v : Term) : Nat → Term → Term
|   n, .var k =>
        if k < n then .var k
        else if k = n then Term.shift n 0 v
        else .var (k - 1)
|   n, .lam u => .lam (subst v (n + 1) u)
|   n, .app t u => .app (subst v n t) (subst v n u)


/-- Substitute `v` for the outermost bound variable — the operation `u[v/x]`. -/
def Term.subst0 (v u : Term) : Term := Term.subst v 0 u

def term23 : Term := .app (.lam (.app (.var 0) (.var 2))) (.var 0)

#eval term23.toString

def tru : Term := (.lam ( .lam (.var 1)) : Term)
#eval tru.toString
#eval (.lam ( .lam (.var 0)) : Term).toString
#eval (tru.subst0 term23).toString
#eval (tru.subst0 (.var 5)).toString
#eval ((Term.var 5).subst0 tru).toString
#eval (term23.subst0 tru).toString
#eval (term23.subst 1 tru).toString


inductive Term.Reduce : Term → Term → Prop where
|   Beta {M N : Term} : Term.Reduce ((Term.lam M).app N) (N.subst0 M)
|   Eta {M : Term} : Term.Reduce (Term.lam (M.app (var 0))) M
|   abs {t t' : Term} : t.Reduce t' → (Term.lam t).Reduce (Term.lam t')
|   applyLeft {t t' : Term} (e : Term) : t.Reduce t' → (t.app e).Reduce (t'.app e)
|   applyRight {t t' : Term} (e : Term) : t.Reduce t' → (e.app t).Reduce (e.app t')

#check Reduce.ReflTransClo Term.Reduce
example : Reduce.TransClo Term.Reduce ((tru.app (.var 0)).app (.var 1)) (.var 0) := by
    unfold tru
    have t₁ := @Term.Reduce.Beta (Term.var 1).lam (Term.var 0)
    simp [Term.subst0, Term.subst, Term.shift] at t₁
    have t₂ := Term.Reduce.applyLeft (Term.var 1) t₁
    have t₃ := @Term.Reduce.Beta (Term.var 1) (Term.var 1)
    simp [Term.subst0, Term.subst] at t₃
    have := Reduce.TransClo.lift t₂
    exact Reduce.TransClo.tail this t₃


    /- have := @Term.Reduce.Beta ((Term.var 1).lam.lam.app (Term.var 0)) (Term.var 1)
    simp [Term.subst0, Term.subst, Term.shift] at this
    have := @Term.Reduce.Beta ((Term.var 1).lam)
    -/
