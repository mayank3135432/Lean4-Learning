import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

structure Circle where
    Centre : Vector ℝ 2
    Radius : ℝ

inductive Circlepoint (C : Circle)
|   cuz : Circlepoint C
|   angled (θ : ℝ) : Circlepoint C

#check Vector.mk
#check Array.mk

#check #[1,4,2]
def Ss := @Vector.mk Nat 3 #[1,4,2]  (by simp)
#eval Ss.get 1
#eval #v[3,4,1] + #v[5,2,1]

#check Real.sin 9

noncomputable def CpToPolar_Coor (c : Circlepoint C) : Vector ℝ 2 :=
    match c with
    |   Circlepoint.cuz => #v[C.Centre.get 1 + C.Radius, C.Centre.get 2]
    |   Circlepoint.angled θ => C.Centre + #v[Real.cos θ, Real.sin θ]

structure Square where
    BotLeft : Vector ℝ 2
    Side : ℝ
