inductive tree (α : Type) : Type where
|   E
|   T (l : tree α) (k : Nat) (v : α) (r : tree α)

def empty_tree (V : Type) : tree V := tree.E

def bound {V : Type} (k : Nat) (t : tree V) : Prop :=
    match t with
    |   tree.E => False
    |   tree.T l x _ r =>
            if k < x then bound k l
            else if k > x then bound k r
            else True

def lookup {V : Type} (default : V) (k : Nat) (t : tree V) : V :=
    match t with
    |   tree.E => default
    |   tree.T l x v r =>
            if k < x then lookup default k l
            else if k > x then lookup default k r
            else v
/-
Fixpoint ForallT {V : Type} (P: key → V → Prop) (t: tree V) : Prop :=
  match t with
  | E ⇒ True
  | T l k v r ⇒ P k v ∧ ForallT P l ∧ ForallT P r
  end.
 -/
@[grind]
def ForallT {V : Type} (P: Nat → V → Prop) (t: tree V) : Prop :=
    match t with
    | tree.E => True
    | tree.T l k v r => (P k v) ∧ ForallT P l ∧ ForallT P r


/-
Inductive BST {V : Type} : tree V → Prop :=
| BST_E : BST E
| BST_T : ∀ l x v r,
    ForallT (fun y _ ⇒ y < x) l →
    ForallT (fun y _ ⇒ y > x) r →
    BST l →
    BST r →
    BST (T l x v r).
Hint Constructors BST : core.
 -/


/-
Fixpoint insert {V : Type} (k : key) (v : V) (t : tree V) : tree V :=
  match t with
  | E ⇒ T E k v E
  | T l x v' r ⇒ if k <? x then T (insert k v l) x v' r
                 else if k >? x then T l x v' (insert k v r)
                      else T l k v r
  end.
 -/

def insertt {α : Type} (k : Nat) (v : α) (t : tree α) : tree α :=
    match t with
    | tree.E => tree.T tree.E k v tree.E
    | tree.T l x v' r =>
        if k < x then tree.T (insertt k v l) x v' r
        else if k > x then tree.T l x v' (insertt k v r)
        else tree.T l k v r

@[grind]
inductive BST {α : Type} : tree α → Prop where
    | BST_E : BST tree.E
    | BST_T : ∀ l x v r,
        ForallT (fun y _ => y < x) l →
        ForallT (fun y _ => y > x) r →
        BST l →
        BST r →
        BST (tree.T l x v r)

/-
Definition t : tree string :=
    T (T E 5 "five" E) 4 "four" (T E 2 "two" E).
 -/

def trex : tree String :=
    tree.T (tree.T tree.E 5 "five" tree.E) 4 "four" (tree.T tree.E 2 "two" tree.E)

theorem empty_tree_is_BST (α : Type) : BST (empty_tree α) := by
    unfold empty_tree
    exact BST.BST_E


/-

Lemma ForallT_insert : ∀ (V : Type) (P : key → V → Prop) (t : tree V),
    ForallT P t → ∀ (k : key) (v : V),
      P k v → ForallT P (insert k v t).
Proof.
  (* FILL IN HERE *) Admitted.

 -/
/-
theorem ForAllT_insert (α : Type) (P : Nat → α → Prop) (t : tree α) (h : ForallT P t)
    (k : Nat) (v : α) (hpkv : P k v) : ForallT P (insertt k v t) := by
    unfold insertt
    split
    rename_i t
    unfold ForallT
    constructor
    exact hpkv
    grind
    rename_i t l x v' r
    split
    rename_i hcond
     -/
@[grind .]
theorem ForAllT_insert (α : Type) (P : Nat → α → Prop) (t : tree α) (h : ForallT P t)
    (k : Nat) (v : α) (hpkv : P k v) : ForallT P (insertt k v t) := by
    fun_induction insertt <;> grind
/-
Theorem insert_BST : ∀ (V : Type) (k : key) (v : V) (t : tree V),
    BST t → BST (insert k v t).
Proof.
  (* FILL IN HERE *) Admitted.
☐
 -/
theorem insert_BST : ∀ (α : Type) (k : Nat) (v : V) (t : tree V),
    BST t → BST (insertt k v t) := by
    intro α k v t hbst
    fun_induction insertt
    grind
    rename_i l x v' r h ihi


    sorry
    sorry
    sorry
