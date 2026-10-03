inductive dim where
|   edges -- zero
|   vertices -- one
deriving Repr, DecidableEq

inductive fmap (dart point : Type) [DecidableEq dart] [DecidableEq point] where
|   V
|   Insert (m : fmap dart point) (d : dart) (p : point)
|   Lint (m : fmap dart point) (k : dim) (d₁ d₂ : dart)
deriving Repr

def mapwithtwodarts : fmap Nat Nat := .Lint (.Insert (.Insert .V 1 1) 2 2) .edges 1 2

def fmap.read {dart point : Type} [DecidableEq dart] [DecidableEq point]
    (m : fmap dart point) (z : dart) : Prop :=
    match m with
    |   V => False
    |   Insert m' x _ => z = x ∨ m'.read z
    |   Lint m' _ _ _ => m'.read z

noncomputable instance fmap_dec {dart point : Type} [DecidableEq dart] [DecidableEq point] (m : fmap dart point) :
    ∀ d : dart, Decidable (m.read d) := by
    intro d
    induction m with
    |   V =>
        simp [fmap.read]
        infer_instance
    |   Insert m d p =>
        simp [fmap.read]
        infer_instance
    |   Lint m k d₁ d₂ =>
        simp [fmap.read]
        infer_instance

#eval mapwithtwodarts
--#eval mapwithtwodarts.read 1
example : mapwithtwodarts.read 1 := by
    simp [mapwithtwodarts, fmap.read]
