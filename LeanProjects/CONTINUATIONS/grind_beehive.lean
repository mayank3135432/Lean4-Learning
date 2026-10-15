theorem ligma (P Q R : Prop) : (P ∧ Q) ∨ R ↔ (P ∨ R) ∧ (Q ∨ R) := by
  grind

#print ligma
#print axioms ligma -- 'ligma' depends on axioms: [propext, Classical.choice, Quot.sound]


#print ligma._proof_1_1

theorem good (P Q R : Prop) : (P ∧ Q) ∨ R ↔ (P ∨ R) ∧ (Q ∨ R) := by
    exact and_or_right
#print axioms good -- 'good' depends on axioms: [propext]

example : ∀ (P Q R : Prop), P ∧ Q ∨ R ↔ (P ∨ R) ∧ (Q ∨ R) := fun P Q R ↦
  Classical.byContradiction
    (Lean.Grind.intro_with_eq (¬(P ∧ Q ∨ R ↔ (P ∨ R) ∧ (Q ∨ R))) ((P ∧ Q ∨ R) = (¬P ∧ ¬R ∨ ¬Q ∧ ¬R)) False
      (Eq.trans (congrArg Not (Lean.Grind.iff_eq (P ∧ Q ∨ R) ((P ∨ R) ∧ (Q ∨ R))))
        (Eq.trans (Lean.Grind.not_eq_prop (P ∧ Q ∨ R) ((P ∨ R) ∧ (Q ∨ R)))
          (congrArg (Eq (P ∧ Q ∨ R))
            (Eq.trans (Lean.Grind.not_and (P ∨ R) (Q ∨ R))
              (congr (congrArg Or (Lean.Grind.not_or P R)) (Lean.Grind.not_or Q R))))))
      fun h ↦
      id
        (Or.casesOn (Lean.Grind.of_eq_eq_true (eq_true h))
          (fun h_1 ↦
            And.casesOn h_1 fun left right ↦
              id
                (Or.casesOn (of_eq_true (Eq.trans (Eq.symm h) (eq_true left)))
                  (fun h_2 ↦
                    And.casesOn h_2 fun left_1 ↦
                      False.elim
                        (Eq.mp
                          (Eq.trans
                            (Eq.symm
                              (Lean.Grind.eq_true_of_and_eq_true_right
                                (Eq.trans
                                  (Eq.trans
                                    (Eq.symm
                                      (Lean.Grind.or_eq_of_eq_false_left
                                        (Lean.Grind.and_eq_of_eq_false_right
                                          (Lean.Grind.not_eq_of_eq_true
                                            (Eq.trans
                                              (Eq.symm
                                                (Lean.Grind.or_eq_of_eq_false_left
                                                  (Lean.Grind.and_eq_of_eq_false_left (eq_false left_1))))
                                              (eq_true left))))))
                                    (Eq.symm h))
                                  (eq_true left))))
                            (Lean.Grind.not_eq_of_eq_true
                              (Eq.trans
                                (Eq.symm
                                  (Lean.Grind.or_eq_of_eq_false_left
                                    (Lean.Grind.and_eq_of_eq_false_left (eq_false left_1))))
                                (eq_true left))))
                          True.intro))
                  fun h_2 ↦
                  And.casesOn h_2 fun left_1 ↦
                    False.elim
                      (Eq.mp
                        (Eq.trans
                          (Eq.symm
                            (Lean.Grind.eq_true_of_and_eq_true_right
                              (Eq.trans
                                (Eq.trans
                                  (Eq.symm
                                    (Lean.Grind.or_eq_of_eq_false_left
                                      (Lean.Grind.and_eq_of_eq_false_right
                                        (Lean.Grind.not_eq_of_eq_true
                                          (Eq.trans
                                            (Eq.symm
                                              (Lean.Grind.or_eq_of_eq_false_left
                                                (Lean.Grind.and_eq_of_eq_false_right (eq_false left_1))))
                                            (eq_true left))))))
                                  (Eq.symm h))
                                (eq_true left))))
                          (Lean.Grind.not_eq_of_eq_true
                            (Eq.trans
                              (Eq.symm
                                (Lean.Grind.or_eq_of_eq_false_left
                                  (Lean.Grind.and_eq_of_eq_false_right (eq_false left_1))))
                              (eq_true left))))
                        True.intro)))
          (Lean.Grind.intro_with_eq (¬(P ∧ Q ∨ R) ∧ ¬(¬P ∧ ¬R ∨ ¬Q ∧ ¬R)) ((¬P ∨ ¬Q) ∧ ¬R ∧ (P ∨ R) ∧ (Q ∨ R)) False
            (Eq.trans
              (congr
                (congrArg And
                  (Eq.trans (Lean.Grind.not_or (P ∧ Q) R) (congrFun' (congrArg And (Lean.Grind.not_and P Q)) ¬R)))
                (Eq.trans (Lean.Grind.not_or (¬P ∧ ¬R) (¬Q ∧ ¬R))
                  (congr
                    (congrArg And
                      (Eq.trans (Lean.Grind.not_and (¬P) ¬R)
                        (congr (congrArg Or (Lean.Grind.not_not P)) (Lean.Grind.not_not R))))
                    (Eq.trans (Lean.Grind.not_and (¬Q) ¬R)
                      (congr (congrArg Or (Lean.Grind.not_not Q)) (Lean.Grind.not_not R))))))
              Lean.Grind._simp_1)
            fun h_1 ↦
            And.casesOn h_1 fun left right ↦
              And.casesOn right fun left_1 ↦
                False.elim
                  (Eq.mp
                    (Eq.trans
                      (Eq.symm
                        (Lean.Grind.eq_true_of_and_eq_true_right
                          (Eq.trans
                            (Eq.trans (Eq.trans (Eq.symm (Lean.Grind.or_eq_of_eq_false_right (eq_false left_1))) h)
                              (congr
                                (congrArg Or
                                  (Lean.Grind.and_eq_of_eq_true_right
                                    (Lean.Grind.not_eq_of_eq_false (eq_false left_1))))
                                (Lean.Grind.and_eq_of_eq_true_right (Lean.Grind.not_eq_of_eq_false (eq_false left_1)))))
                            (eq_true left))))
                      (Lean.Grind.eq_false_of_not_eq_true
                        (Eq.trans
                          (Eq.symm
                            (Lean.Grind.or_eq_of_eq_false_left
                              (Lean.Grind.not_eq_of_eq_true
                                (Eq.trans
                                  (Eq.trans
                                    (Eq.trans
                                      (Eq.trans
                                        (Eq.symm
                                          (Lean.Grind.and_eq_of_eq_true_right
                                            (Lean.Grind.eq_true_of_and_eq_true_right
                                              (Eq.trans
                                                (Eq.trans
                                                  (Eq.trans
                                                    (Eq.symm (Lean.Grind.or_eq_of_eq_false_right (eq_false left_1))) h)
                                                  (congr
                                                    (congrArg Or
                                                      (Lean.Grind.and_eq_of_eq_true_right
                                                        (Lean.Grind.not_eq_of_eq_false (eq_false left_1))))
                                                    (Lean.Grind.and_eq_of_eq_true_right
                                                      (Lean.Grind.not_eq_of_eq_false (eq_false left_1)))))
                                                (eq_true left)))))
                                        (Eq.symm (Lean.Grind.or_eq_of_eq_false_right (eq_false left_1))))
                                      h)
                                    (congr
                                      (congrArg Or
                                        (Lean.Grind.and_eq_of_eq_true_right
                                          (Lean.Grind.not_eq_of_eq_false (eq_false left_1))))
                                      (Lean.Grind.and_eq_of_eq_true_right
                                        (Lean.Grind.not_eq_of_eq_false (eq_false left_1)))))
                                  (eq_true left)))))
                          (eq_true left))))
                    True.intro))))
