namespace DiscFlow

variable {X : Type}
def iter (f : X → X) (n : Nat) : X → X := fun x =>
    match n with
    |   0 => x
    |   m + 1 => f (iter f m x)


theorem hiter [DecidableEq X] (F : X → X) (n : Nat) (x : X) : iter F n (F x) = iter F (n + 1) x := by
    induction n with
    |   zero =>
            simp [iter]
    |   succ n hn =>
            simp [iter] at hn
            simp [iter]
            rw [hn]

theorem hiter' [DecidableEq X] (F : X → X) (n : Nat) (x : X) : iter F n (F x) = F (iter F n x) := by
    rw [hiter F n x]
    simp [iter]



def trace (f : X → X) (x : X) : Nat → X := fun n => iter f n x

def Fix (F : X → X) (x : X) : Prop := x = F x

def Conv (F : X → X) (x : X) := ∃ n, Fix F (iter F n x)

inductive ReachesFix (F : X → X) : X → Type where
|   trivial {x : X} (hx : x = F x) : ReachesFix F x
|   step {x₁ : X} (t₁ : ReachesFix F (F x₁)) : ReachesFix F x₁

/- def ReachesFix.revstep (F : X → X) : ∀ x₁, ReachesFix F x₁ → ReachesFix F (F x₁) := by
    intro x hx
    cases hx with
    |   trivial hx =>
            rw [←hx]
            exact ReachesFix.trivial hx
    |   step t₁ =>
            exact t₁
-/
def ReachesFix.revstep {F : X → X} {x : X} (R : ReachesFix F x) : ReachesFix F (F x) :=
    match R with
    |   trivial hx => by
            rw [← hx]
            exact R
    |   step t₁ => t₁
#print ReachesFix.revstep

def ReachesFix.size {F : X → X} {x : X} (R : ReachesFix F x) : Nat :=
    match R with
    |   trivial _ => 0
    |   step R' => 1 + R'.size

#print ReachesFix.size

theorem ReachesFix_dec (F : X → X) {x : X} (R : ReachesFix F x) (hnx : x ≠ F x) : R.size = 1 + (R.revstep).size := by
    cases R with
    |   trivial hx =>
            exact False.elim (hnx hx)
    |   @step x R' =>
            simp [ReachesFix.size, ReachesFix.revstep]
/- theorem ReachesFix_dec' (F : X → X) {x : X} (R : ReachesFix F x) (hR : R.size = 1 + (R.revstep).size) : x ≠ F x := by
    induction R with
        |   trivial hx =>
                simp [ReachesFix.size, ReachesFix.revstep] at hR
                grind
        |   @step x R' t_ih =>
                simp [ReachesFix.size, ReachesFix.revstep] at hR

                sorry -/

theorem Suffer [DecidableEq X] (F : X → X) {x : X} (R : ReachesFix F x) : Conv F x := by
    simp [Conv, Fix]
    induction R with
    |   @trivial x hx =>
            refine ⟨0, ?_⟩
            simp [iter]
            exact hx
    |   @step x R' t_ih =>
            rcases t_ih with ⟨n, hn⟩
            refine ⟨n + 1, ?_⟩
            simp [iter]
            rw [hiter' F n x] at hn
            exact hn

#check Classical.choose_spec

def Suffer'_lemma [DecidableEq X] (F : X → X) {x : X} (n : Nat) (hn : Fix F (iter F n x)) : ReachesFix F x := by
    induction n generalizing x with
    |   zero =>
            simp [Fix, iter] at hn
            exact ReachesFix.trivial hn
    |   succ n hInd =>
            simp [iter] at hn
            rw [← (hiter' F n x)] at hn
            exact ReachesFix.step (@hInd (F x) hn)

noncomputable def Suffer' [DecidableEq X] (F : X → X) {x : X} (hC : Conv F x) : ReachesFix F x := by
    simp [Conv] at hC
    have hn := Classical.choose_spec hC
    exact Suffer'_lemma F ((Classical.choose hC)) hn

#check False.elim


theorem map_preserves_conv [DecidableEq X] (F : X → X) (x : X) (hx : Conv F x) : Conv F (F x) := by
    rcases hx with ⟨n, hn⟩
    simp [Conv]
    induction n with
    |   zero =>
            simp [iter] at hn
            refine ⟨0, by grind [Fix, iter]⟩
    |   succ n hInd =>
            simp [iter, Fix] at hn
            simp [Fix]
            refine ⟨n, ?_⟩
            have := hiter F n x
            rw [hiter]
            rw [← hiter' F n x] at hn
            simp [iter]
            rw [← (hiter' F n x)]
            grind



#check Classical.choose
--noncomputable def ntoFix [DecidableEq X] (F : X → X) (x : X) (hx : Conv F x) : Nat := Classical.choose hx

/- theorem hntoFix [DecidableEq X] (F : X → X) (x : X) (hx : Conv F x) :
    ntoFix F x hx = 1 + (ntoFix F (F x) (map_preserves_conv F x hx)) := by
    --simp [ntoFix, Classical.choose, iter, Fix]

    sorry
 -/
/-

def loop [DecidableEq X] (F : X → X) (x : X) (hx : Conv F x) : X :=
    if x = F x then x
    else loop F (F x) (map_preserves_conv F x hx)
    termination_by Classical.choose hx
    decreasing_by
        rename_i inst hnx
        sorry -/



def loop [DecidableEq X] (F : X → X) (x : X) (R : ReachesFix F x) : X :=
    if x = F x then x
    else loop F (F x) (R.revstep)
    termination_by R.size
    decreasing_by
        rename_i hnx
        simp [(ReachesFix_dec F R hnx)]


end DiscFlow
