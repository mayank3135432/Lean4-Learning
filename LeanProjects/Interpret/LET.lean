import Std.Data.HashMap
open Std (HashMap)

namespace LET
abbrev Var := String
abbrev Val := Int ⊕ Bool
abbrev Env := HashMap String Val

inductive Term where
  | Const : Int → Term
  | IsZero : Term → Term
  | Cond : Term → Term → Term  → Term
  | Var : Var → Term
  | Diff : Term → Term → Term
  | Let : Var → Term → Term → Term

#check HashMap String
#check HashMap.get
def Term.Eval : Term → Env → Except String Val
  | Const n, Γ => .ok (Sum.inl n)
  | IsZero Ex, Γ =>
    match Ex.Eval Γ with
      | .ok v => if v = Sum.inl 0 then .ok (Sum.inr true) else .ok (Sum.inr false)
      | .error ε => .error ε
  | Cond Ex Ext Exf, Γ =>
    match Ex.Eval Γ with --= Sum.inr true then Ext.Eval Γ else Exf.Eval Γ -- revisit later
      | .ok v =>
        if v = (Sum.inr true) then (Ext.Eval Γ)
        else if v = (Sum.inr false) then (Exf.Eval Γ)
        else .error "v is not a bool"
      | err => err
  | Var x, Γ => if hx : x ∈ Γ then .ok (Γ.get x hx) else .error "Var not in Env"
  | Diff Ex Ey, Γ =>
    match Ex.Eval Γ, Ey.Eval Γ with
      | .ok x, .ok y =>
        match x, y with
          | Sum.inl ix, Sum.inl iy => .ok (Sum.inl (ix - iy))
          | _, _ => .error "Not Int ?"
      | _, _ => .error "stoopid"
  | Let x Ex Body, Γ =>
    match Ex.Eval Γ with
      | .ok v => Body.Eval (Γ.insert x v)
      | err => err



namespace Examples

-- Represents:
-- let y = 0 in
--   if (isZero y) then 42 else (y - 1)
def complexProgram : Term :=
  Term.Let "y" (Term.Const 0) (
    Term.Cond
      (Term.IsZero (Term.Var "y"))
      (Term.Const 42)
      (Term.Diff (Term.Var "y") (Term.Const 1))
  )
#eval complexProgram.Eval {}


end Examples

end LET

namespace PROC

abbrev Var := String

inductive Term where
  | Const : Int → Term
  | IsZero : Term → Term
  | Cond : Term → Term → Term  → Term
  | Var : Var → Term
  | Diff : Term → Term → Term
  | Let : Var → Term → Term → Term


abbrev Val := Int ⊕ Bool
abbrev Env := HashMap String Val
inductive Proc where
  | procedure : Var → Term → Env → Proc


def Term.Eval : Term → Env → Except String Val
  | Const n, Γ => .ok (Sum.inl n)
  | IsZero Ex, Γ =>
    match Ex.Eval Γ with
      | .ok v => if v = Sum.inl 0 then .ok (Sum.inr true) else .ok (Sum.inr false)
      | .error ε => .error ε
  | Cond Ex Ext Exf, Γ =>
    match Ex.Eval Γ with --= Sum.inr true then Ext.Eval Γ else Exf.Eval Γ -- revisit later
      | .ok v =>
        if v = (Sum.inr true) then (Ext.Eval Γ)
        else if v = (Sum.inr false) then (Exf.Eval Γ)
        else .error "v is not a bool"
      | err => err
  | Var x, Γ => if hx : x ∈ Γ then .ok (Γ.get x hx) else .error "Var not in Env"
  | Diff Ex Ey, Γ =>
    match Ex.Eval Γ, Ey.Eval Γ with
      | .ok x, .ok y =>
        match x, y with
          | Sum.inl ix, Sum.inl iy => .ok (Sum.inl (ix - iy))
          | _, _ => .error "Not Int ?"
      | _, _ => .error "stoopid"
  | Let x Ex Body, Γ =>
    match Ex.Eval Γ with
      | .ok v => Body.Eval (Γ.insert x v)
      | err => err

def applyProc : Proc → Val → Except String Val
  | Proc.procedure x body Γ, v => body.Eval (Γ.insert x v)

end PROC
