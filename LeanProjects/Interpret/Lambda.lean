/-  e ::= x ∣ λ x . e ∣ e e , {\displaystyle e::=x\mid \lambda x{\text{.}}e\mid e\,e,} -/
inductive Term : Type where
|   var (s : String)
|   func (x : String) (body : Term)
|   apply (t : Term) (s : Term)
deriving Repr

def Term.ToString : Term → String
  | .var x => x
  | .func x e => s!"(λ {x}. {Term.ToString e})"
  | .apply e₁ e₂ => s!"(@ {Term.ToString e₁} {Term.ToString e₂})"

def Tid : Term := .func "x" (.var "x")

def Ttrue : Term := .func "x" (.func "y" (.var "x"))

#print Tid
#eval Tid.ToString
#eval Ttrue.ToString
