namespace Cpoint
inductive Garbage where
|   bot : Garbage


/- variable (Cell : Type) (Addr : Type) (Var : Type)
abbrev Loc := Addr ⊕ Cell
abbrev Ref := Addr ⊕ Int ⊕ Unit
abbrev pointsTo := Addr → Cell -- *
abbrev adderessOf := Cell → Addr -- & -/
--abbrev holds := Cell → Ref
variable {Cell : Type} {Addr : Type} {Var : Type}
structure Model where
    pointsTo : Addr → Cell
    adderessOf : Cell → Addr
    h_left : ∀ x, pointsTo (adderessOf x) = x
    h_right : ∀ x, adderessOf (pointsTo x) = x
    hold : Addr ⊕ Cell → Addr ⊕ Int ⊕ Garbage
    hold_addr_fix : ∀ a, hold (Sum.inl a) = (Sum.inl a)
    denotes : Var → Cell
    denote_inj := ∀ v w, denotes v = denotes w → v = w
    -- denotes is injective

inductive CType where
  | int
  | ptr (t : CType)

inductive lexpr where
|   var (v : Var)
|   asterik (l : lexpr)
|   ampersand (l : lexpr)

inductive rexpr where
|   num (n : Int)
|   lex (l : @lexpr Var)


inductive Stmt where
|   decl (t : CType) (v : Var)
|   assign  (l : @lexpr Var ) (r : @rexpr Var)
|   print (l : @lexpr Var)

-- LEval S x = S.denotes x
-- LEval S *lex = S.pointsto (S.holds (LEval S lex))
-- LEval S *lex = S.addressof (LEval S lex)
def LEval (S : @Model Cell Addr Var) (lex : @lexpr Var) : Addr ⊕ Cell := sorry

/-
def LEval (S : @Model Cell Addr Var) (lex : @lexpr Var) : Addr ⊕ Cell :=
    match lex with
    |   .var x => Sum.inr (S.denotes x)

    |   .asterik lex' =>
            let ll := (S.hold (LEval S lex'))
            if ll.isLeft then S.pointsTo ll else sorry -/
