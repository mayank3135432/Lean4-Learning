/-

2 Semantic Engineering

Numerous questions arise: Does every expression simplify to an answer? Could the simplification yield multiple answers? What if the simplification process never finishes? What if multiple rewrite rules are applicable for reduction? Which one do we choose? Does it matter which one we choose first? In terms of efficiency? In terms of correctness? What does `correctness' mean anyway? What other machinery is needed to carry out simplification besides the expressions themselves, et cetera.

A semantic engineer tasked with designing a programming language is concerned with such questions, many of which have subtleties that miss the casual eye. The answer involves comparing multiple choices in the design space, with competing requirements inevitably yielding to some compromises, not uncommon in engineering design.
 -/

inductive Term : Type where
|   NumCons (n : Nat)
|   PlusExp : Term → Term → Term

/- def RedAdd : Term → Term := fun t₁ t₂ =>
    match t₁, t₂ with
    |   .PlusExp (.NumCons n₁) (.NumCons n₂), .NumCons (n₁ + n₁) => True  -/

inductive Term.Reduce : Term → Term → Prop where
|   Addition {n₁ n₂ : Nat} :
        Term.Reduce ((Term.NumCons n₁).PlusExp (.NumCons n₂)) (.NumCons (n₁ + n₂))
|   Left {e₁ e₁' e₂ : Term} : e₁.Reduce e₁' → (e₁.PlusExp e₂).Reduce (e₁'.PlusExp e₂)
|   Right {e₁ e₂' e₂ : Term} : e₁.Reduce e₂' → (e₁.PlusExp e₂).Reduce (e₁.PlusExp e₂')
