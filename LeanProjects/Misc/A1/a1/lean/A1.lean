-- =============================================================================
-- CS1.402 Principles of Programming Languages (PoPL 2026-Monsoon @ IIITH)
-- Assignment 1: Functional Programming & List Processing (Lean 4 Component)
-- =============================================================================

namespace A1

-- Algebraic Data Type for P07 (Nested List Structure)
inductive NestedList (α : Type) where
  | elem : α → NestedList α
  | list : List (NestedList α) → NestedList α

-- Algebraic Data Type for P11, P12, P13 (Modified Run-Length Encoding Item)
inductive RLEItem (α : Type) where
  | single : α → RLEItem α
  | run : Nat → α → RLEItem α
  deriving BEq, Repr

-- P01 (*): Find the last element of a list.
def myLast {α : Type} (l : List α) : Option α :=
  match l with
  | [] => none
  | [a] => a
  | _ :: xs => myLast xs

#eval myLast [1,3,2,5]
#eval @myLast Nat []
#eval @myLast String ["Hello", "hi", "qwert"]
#eval myLast ["Hello", "hi", "qwert"]
-- P02 (*): Find the last but one element of a list.
def myButLast {α : Type} (l : List α) : Option (List α) :=
  match l with
  | [] => none
  | [_] => none -- [b, a]
  | b :: [a] => some [b,a]
  | _ :: b :: xs => myButLast (b :: xs)

#eval myButLast [1,2,3,4,5]
#eval myButLast [8]
#eval @myButLast Nat []

-- P03 (*): Find the K'th element of a list (1-indexed).
def elementAt {α : Type} (l : List α) (k : Nat) : Option α :=
  match k with
  | 0 => none
  | 1 => match l with
    | [] => none
    | a :: _ => a
  | n + 1 => elementAt l.tail n
#eval elementAt [3,2,1,5,7] 2
#eval elementAt ([] : List Nat) 5

-- P04 (*): Find the number of elements of a list.
def myLength {α : Type} (l : List α) : Nat :=
  match l with
  | [] => 0
  | _ :: as => 1 + myLength as

--def accumu {α : Type} ()
-- P05 (*): Reverse a list.
def myReverse {α : Type} (l : List α) : List α :=
  let rec accu (z : List α) (ls : List α) :=
    match ls with
    | [] => z
    | a :: as => accu (a :: z) as
  accu [] l

#eval myReverse  [9,5,1]

-- P06 (*): Find out whether a list is a palindrome.
def isPalindrome {α : Type} [BEq α] (l : List α) : Bool :=
  sorry

-- P07 (**): Flatten a nested list structure.
def myFlatten {α : Type} (nl : NestedList α) : List α :=
  sorry

-- P08 (**): Eliminate consecutive duplicates of list elements.
def compress {α : Type} [BEq α] (l : List α) : List α :=
  sorry

-- P09 (**): Pack consecutive duplicates of list elements into sublists.
partial def pack {α : Type} [BEq α] (l : List α) : List (List α) :=
  sorry

-- P10 (**): Run-length encoding of a list.
def encode {α : Type} [BEq α] (l : List α) : List (Nat × α) :=
  sorry

-- P11 (**): Modified run-length encoding.
def encodeModified {α : Type} [BEq α] (l : List α) : List (RLEItem α) :=
  sorry

-- P12 (**): Decode a run-length encoded list.
def decode {α : Type} [BEq α] (l : List (RLEItem α)) : List α :=
  sorry

-- P13 (**): Run-length encoding of a list (direct solution).
def encodeDirect {α : Type} [BEq α] (l : List α) : List (RLEItem α) :=
  sorry

-- P14 (*): Duplicate the elements of a list.
def dupli {α : Type} (l : List α) : List α :=
  sorry

-- P15 (**): Replicate the elements of a list a given number of times.
def repli {α : Type} (l : List α) (n : Nat) : List α :=
  sorry

-- P16 (**): Drop every N'th element from a list (1-indexed).
def dropEvery {α : Type} (l : List α) (n : Nat) : List α :=
  sorry

-- P17 (*): Split a list into two parts; the length of the first part is given.
def split {α : Type} (l : List α) (n : Nat) : List α × List α :=
  sorry

-- P18 (**): Extract a slice from a list (1-indexed, s and e inclusive).
def slice {α : Type} (l : List α) (s e : Nat) : List α :=
  sorry

-- P19 (**): Rotate a list N places to the left.
def rotate {α : Type} (l : List α) (n : Int) : List α :=
  sorry

-- P20 (*): Remove the K'th element from a list (1-indexed).
def removeAt {α : Type} (l : List α) (n : Nat) : List α × Option α :=
  sorry

-- P21 (*): Insert an element at a given position into a list (1-indexed).
def insertAt {α : Type} (e : α) (l : List α) (i : Nat) : List α :=
  sorry

-- P22 (*): Create a list containing all integers within a given range.
partial def myRange (s e : Int) : List Int :=
  sorry

-- P23 (**): Extract a given number of randomly selected elements from a list.
partial def rndSelect {α : Type} (l : List α) (x : Nat) : IO (List α) :=
  sorry

-- P24 (*): Lotto: Draw N different random numbers from the set 1..M.
partial def lottoSelect (x y : Nat) : IO (List Nat) :=
  sorry

-- P25 (*): Generate a random permutation of the elements of a list.
partial def rndPermu {α : Type} (l : List α) : IO (List α) :=
  sorry

end A1
