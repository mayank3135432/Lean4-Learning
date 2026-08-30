inductive Permutation {A : Type} : List A -> List A -> Prop where
| perm_nil : Permutation [] []
| perm_skip : ∀ (x : A) (l l' : List A),
            Permutation l l' ->
            Permutation (x :: l) (x :: l')
| perm_swap : ∀ (x y : A) (l : List A),
            Permutation (y :: x :: l) (x :: y :: l)
| perm_trans : ∀ l l' l'' : List A,
                Permutation l l' ->
                Permutation l' l'' ->
                Permutation l l''
--inductive Exp where
