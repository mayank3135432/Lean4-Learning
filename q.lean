/-
1.  Given the inductive definition of list below in Lean,
write a program called append which takes two lists and
concatenates them.
 -/
/- inductive myList {α : Type u} : Type u
|   nil
|   cons (a : α) (l : @myList α)

#check List

def MyList.append -/

def MyAppend (l₁ : List α) (l₂ : List α) : List α :=
    match l₁ with
    |   [] => l₂
    |   a :: as => a :: MyAppend as l₂

#eval MyAppend [1,2,5,3] [7,1,3,7,3]
#eval MyAppend [1,2,5,3] []
#eval @MyAppend Nat [] []


/-
(Forall P x -> Q x) -> (Forall P x) -> (Forall Q x)
 -/

example {P Q : α → Prop} : (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) :=
    fun hPQ hP => fun x => (hPQ x) (hP x)


example {P Q : α → Prop} : (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) := by
    intro hPQ hP x
    have this₁ := hP x
    have this₂ := hPQ x
    apply this₂
    exact this₁


example : (∀ p : Prop, p ∨ ¬p) → (∀ q : Prop, ¬¬q → q) :=
    fun llm q hnnq => Or.resolve_right (llm q) hnnq

--example {P : Prop} : False → P := by apply?


example : (∀ p : Prop, p ∨ ¬p) → (∀ q : Prop, ¬¬q → q) :=
    fun h q hnnq => Or.elim (h q) (fun w : q => w) fun hnq => (False.elim (hnnq hnq))

theorem yoo : (∀ p : Prop, p ∨ ¬p) → (∀ q : Prop, ¬¬q → q) := by
    intro h q hnnq
    have hq := h q
    apply Or.elim hq
    intro qu
    exact qu
    intro hnq
    have := hnnq hnq
    apply False.elim
    exact this

#print yoo

theorem yoo' : (∀ p : Prop, p ∨ ¬p) → (∀ q : Prop, ¬¬q → q) := by grind

#print yoo'
#print yoo'._proof_1_1
