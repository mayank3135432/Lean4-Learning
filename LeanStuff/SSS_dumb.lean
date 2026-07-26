import Mathlib
import Hammer

open Finset
@[grind]
structure DeterministicFA (α β : Type) (Alphabet : Finset β) [DecidableEq α] [DecidableEq β] where
  State : Finset α
  Transition : α → β → α

  transition_mem :
    ∀ {q a},
      q ∈ State →
      a ∈ Alphabet →
      Transition q a ∈ State

  startState : α
  start_mem : startState ∈ State

  Final : Finset α
  final_subset : Final ⊆ State


@[grind]
def RunHelp [DecidableEq α] [DecidableEq β] (Alphabet : Finset β)
    (M : DeterministicFA α β Alphabet) : (l : List β) → (halphabet : ∀ a ∈ l, a ∈ Alphabet ) → (q : α) → (hstate : q ∈ M.State) → Bool
| [], _, q, hq =>
    decide (q ∈ M.Final)
| a :: t, haa, q, hq =>
    have ha : a ∈ Alphabet := by grind
    have hnext :
        M.Transition q a ∈ M.State :=
      M.transition_mem hq ha
    have han : ∀ a ∈ t, a ∈ Alphabet := by grind
    RunHelp Alphabet M t han (M.Transition q a) hnext

@[grind]
def Run [DecidableEq α] [DecidableEq β] (Alphabet : Finset β)
    (M : DeterministicFA α β Alphabet) (l : List β)
    (halphabet : ∀ a ∈ l, a ∈ Alphabet) : Bool :=
    RunHelp Alphabet M l halphabet M.startState (M.start_mem)

def myFA : DeterministicFA ℕ ℕ {0, 1} where
  State := {1,2,3}

  Transition := fun q a =>
    match q, a with
    | 1,0 => 1
    | 1,1 => 2
    | 2,0 => 3
    | 2,1 => 2
    | 3,0 => 2
    | 3,1 => 2
    | _,_ => 1

  transition_mem := by
    intro q a hq ha
    fin_cases hq <;> fin_cases ha <;> grind

  startState := 1

  start_mem := by
    simp

  Final := {2}

  final_subset := by
    simp

#eval Run {0,1} myFA [0,1, 0] (by grind [myFA])


/-Accept odd # 1's -/
def EvenOddFA : DeterministicFA String ℕ {0, 1} where
    State := {"even", "odd"}
    Transition := fun q a =>
        match q, a with
        | "even", 0 => "even"
        | "even", 1 => "odd"
        | "odd", 0 => "odd"
        | "odd", 1 => "even"
        | _, _ => "even"
    transition_mem := by
        intro q a hq ha
        fin_cases hq <;> fin_cases ha <;> grind
    startState := "even"
    start_mem := by simp
    Final := {"odd"}
    final_subset := by grind

-- Need 4 lemmas on RunHelp. Based on Current State and Head of Input
theorem hEvenOddFA (input : List ℕ) (hinput : ∀ i ∈ input, i ∈ {0, 1}):
    Run {0, 1} EvenOddFA input hinput  ↔ ¬ 2 ∣ input.count 1 := by
    constructor
    · induction input
      · simp
        grind [EvenOddFA]
      · rename_i head tail tail_ih
        by_cases hhead : head = 0
        · have qnow := "even"
          by_cases hq : qnow = "even"
          · have : RunHelp {0,1} EvenOddFA (head :: tail) (by grind) qnow (by grind [EvenOddFA]) = 0 := by
              sorry

            sorry
          · sorry
        · sorry
    · induction input
      · simp
      · rename_i head tail tail_ih
        by_cases hhead : head = 0
        · have qnow := "even"
          by_cases hq : qnow = "even"
          · have : RunHelp {0,1} EvenOddFA (head :: tail) (by grind) qnow (by grind [EvenOddFA]) = 0 := by
              sorry

            sorry
          · sorry
        · sorry


@[grind]
def Lang (alphabet : Finset β) :=
  {lo : Set (List β) // ∀ words ∈ lo, ∀ letter ∈ words, letter ∈ alphabet}
instance {β : Type} [DecidableEq β] (Alphabet : Finset β) : Union (Lang Alphabet) where
  union L₁ L₂ :=
    ⟨
      L₁.1 ∪ L₂.1,
      by
        intro w hw a ha
        rcases hw with hw | hw
        · exact L₁.2 w hw a ha
        · exact L₂.2 w hw a ha
    ⟩

def MacceptsWord {α β : Type} [DecidableEq α] [DecidableEq β] (Alphabet : Finset β)
  (L : Lang Alphabet) (M : DeterministicFA α β Alphabet ) (hM : M.Alphabet = Alphabet)
  (word : List β) (hword : ∀ letter ∈ word, letter ∈ M.Alphabet) : Prop :=
  Run M word (by
    intro a ha
    exact hword a ha
  )




def MrecognisesLang {α β : Type} [DecidableEq α] [DecidableEq β] (Alphabet : Finset β)
  (L : Lang Alphabet) (M : DeterministicFA α β) (hM : M.Alphabet = Alphabet) : Prop :=
  ∀ word : List β, (hword : ∀ letter ∈ word, letter ∈ M.Alphabet) → word ∈ L.val ↔ MacceptsWord Alphabet L M hM word (by grind)

def ProdDFAOr {α β : Type} [DecidableEq α] [DecidableEq β] (Alphabet : Finset β)
  (M₁ : DeterministicFA α β) (hM₁ : M₁.Alphabet = Alphabet)
  (M₂ : DeterministicFA α β) (hM₂ : M₂.Alphabet = Alphabet) : DeterministicFA (Prod α α) β := {
    State := M₁.State.product M₂.State
    Alphabet := Alphabet
    Transition := fun q a => (M₁.Transition q.1 a, M₂.Transition q.2 a)
    transition_mem := by simp ; grind
    startState := ⟨M₁.startState, M₂.startState⟩
    start_mem := by simp ; grind
    Final :=  (M₁.State.product M₂.State).filter (fun q => q.1 ∈ M₁.Final ∨ q.2 ∈ M₂.Final)
    final_subset := by simp
  }

theorem UnionClosure {α β : Type} [DecidableEq α] [DecidableEq β] (Alphabet : Finset β)
  (L₁ : Lang Alphabet) (M₁ : DeterministicFA α β) (hM₁ : M₁.Alphabet = Alphabet)
  (L₂ : Lang Alphabet) (M₂ : DeterministicFA α β) (hM₂ : M₂.Alphabet = Alphabet)
  (h₁ : MrecognisesLang Alphabet L₁ M₁ hM₁) (h₂ : MrecognisesLang Alphabet L₂ M₂ hM₂) :
    ∃ M : DeterministicFA (Prod α α) β, (hM : M.Alphabet = Alphabet) → MrecognisesLang Alphabet (L₁ ∪ L₂) M hM := by
    let Ma : DeterministicFA (Prod α α) β := ProdDFAOr Alphabet M₁ hM₁ M₂ hM₂
    use Ma
    intro hM
    simp_all only [Ma]
    unfold MrecognisesLang
    unfold MacceptsWord
    intro word hword
    constructor
    · induction word
      · intro hletter
        simp_all only [Ma]

        sorry
      sorry




    sorry


def A : Finset Nat := {1, 2}
def B : Finset String := {"a", "b"}
#check A.product B


--- Still in Work
structure NonDeterministicFAwithoutEpsilonTrans (α β : Type) [DecidableEq α] [DecidableEq β] where
  State : Finset α
  Alphabet : Finset β

  Transition : α → β → Finset α

  transition_mem :
    ∀ {q a},
      q ∈ State →
      a ∈ Alphabet →
      Transition q a ⊆ State

  startState : α
  start_mem : startState ∈ State

  Final : Finset α
  final_subset : Final ⊆ State
