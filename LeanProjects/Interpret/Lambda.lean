import LeanProjects.ARS.utils
import LeanProjects.ARS.ars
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

def Term.Replace' (t : Term) (s₁ : String) (s₂ : String) : Term :=
  match t with
  | .var s => if s = s₁ then var s₂ else var s
  | .func x body =>
    let xoo := if x = s₁ then s₂ else x
    Term.func xoo (body.Replace' s₁ s₂)
  | .apply t' s' => .apply (t'.Replace' s₁ s₂) (s'.Replace' s₁ s₂)


def Term.ReplaceTerm (t : Term) (s₁ : String) (ty : Term) : Term :=
  match t with
  | .var s => if s = s₁ then ty else var s
  | .func x body => Term.func x (body.ReplaceTerm s₁ ty)
  | .apply t' s' => .apply (t'.ReplaceTerm s₁ ty) (s'.ReplaceTerm s₁ ty)

#eval (Ttrue.Replace' "x" "z").ToString
#eval (Ttrue.ReplaceTerm "z" (Term.var "z")).ToString

/-
inductive Term.Reduce : Term → Term → Prop
  | EifTrue (r₂ r₃ : Term) :
      Reduce (.Cond .true r₂ r₃) r₂
  | EifFalse (r₁ r₃ : Term) :
      Reduce (.Cond .false r₁ r₃) r₃
  | EifStep (t t' r₂ r₃ : Term) :
      Reduce t t' →
      Reduce (.Cond t r₂ r₃) (.Cond t' r₂ r₃) -/
inductive Term.Reduce : Term → Term → Prop
| αred : Term.Reduce (func x r) (func y (r.Replace' x y))
| βred : Term.Reduce (.apply (.func x y) s) (y.ReplaceTerm x s)
