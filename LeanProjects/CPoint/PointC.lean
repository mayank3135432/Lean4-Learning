namespace Cpoint
inductive Garbage where
|   bot : Garbage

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
    -- denotes is injective for NOW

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

-- wrapper around MODEL.pointsTo
def deref (S : @Model Cell Addr Var) (x : Addr ⊕ Cell) : Addr ⊕ Cell ⊕ Garbage :=
  match S.hold x with
  | .inl a => .inr (.inl (S.pointsTo a))
  | .inr _ => .inr (.inr .bot)


-- LEval S x = S.denotes x
-- LEval S *lex = S.pointsto (S.holds (LEval S lex))
-- LEval S *lex = S.addressof (LEval S lex)
def LEval (S : @Model Cell Addr Var) : @lexpr Var → Addr ⊕ Cell ⊕ Garbage
|   .var v => .inr (.inl (S.denotes v))
|   .asterik l =>
        match LEval S l with
        |   .inl a => deref S (.inl a)
        |   .inr (.inl c) => deref S (.inr c)
        |   .inr (.inr g) => .inr (.inr g)
|   .ampersand l =>
        match LEval S l with
        |   .inr (.inl c) => .inl (S.adderessOf c)
        |   .inl _ => .inr (.inr .bot)
        |   .inr (.inr g) => .inr (.inr g)

-- REval S n = n
-- REval S lex = S.hold (REval S lex) -- LEval ?
def REval (S : @Model Cell Addr Var) : @rexpr Var → Addr ⊕ Int ⊕ Garbage
|   .num n => Sum.inr (Sum.inl n)
|   .lex l =>
        match LEval S l with
        |   .inl addr => S.hold (Sum.inl addr)
        |   .inr (.inl f) => S.hold (Sum.inr f)
        |   _ => Sum.inr (Sum.inr Garbage.bot)



namespace examples
/-
def der : @Model Nat Nat String where
  pointsTo :=  -/

end examples







end Cpoint
