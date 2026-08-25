-- =============================================================================
-- CS1.402 Principles of Programming Languages (PoPL 2026-Monsoon @ IIITH)
-- Assignment 1: Functional Programming & List Processing (Lean 4 Component)
-- =============================================================================
namespace A1

-- =============================================================================
-- Algebraic Data Types
-- =============================================================================

inductive NestedList (α : Type) where
  | elem : α → NestedList α
  | list : List (NestedList α) → NestedList α

inductive RLEItem (α : Type) where
  | single : α → RLEItem α
  | run : Nat → α → RLEItem α
  deriving BEq, Repr


-- =============================================================================
-- P01 (*): Find the last element of a list.
-- =============================================================================

def myLast {α : Type} (l : List α) : Option α :=
  match l with
  | [] => none
  | [x] => some x
  | _ :: xs => myLast xs


-- =============================================================================
-- P02 (*): Find the last but one element of a list.
-- Note: Given type is Option (List α), so result is a singleton list.
-- =============================================================================

def myButLast {α : Type} (l : List α) : Option (List α) :=
  match l with
  | x :: _ :: [] => some [x]
  | _ :: xs => myButLast xs
  | _ => none


-- =============================================================================
-- P03 (*): Find the K'th element of a list (1-indexed).
-- =============================================================================

def elementAt {α : Type} (l : List α) (k : Nat) : Option α :=
  match l, k with
  | [], _ => none
  | _, 0 => none
  | x :: _, 1 => some x
  | _ :: xs, k + 1 => elementAt xs k


-- =============================================================================
-- P04 (*): Find the number of elements of a list.
-- =============================================================================

def myLength {α : Type} (l : List α) : Nat :=
  match l with
  | [] => 0
  | _ :: xs => 1 + myLength xs


-- =============================================================================
-- P05 (*): Reverse a list.
-- =============================================================================

def myReverse {α : Type} (l : List α) : List α :=
  let rec go (l : List α) (acc : List α) : List α :=
    match l with
    | [] => acc
    | x :: xs => go xs (x :: acc)
  go l []


-- =============================================================================
-- P06 (*): Find out whether a list is a palindrome.
-- =============================================================================

def isPalindrome {α : Type} [BEq α] (l : List α) : Bool :=
  l == myReverse l


-- =============================================================================
-- P07 (**): Flatten a nested list structure.
-- =============================================================================

def myFlatten {α : Type} (nl : NestedList α) : List α :=
  match nl with
  | NestedList.elem x => [x]
  | NestedList.list xs =>
      let rec flattenList (xs : List (NestedList α)) : List α :=
        match xs with
        | [] => []
        | x :: rest => myFlatten x ++ flattenList rest
      flattenList xs


-- =============================================================================
-- P08 (**): Eliminate consecutive duplicates.
-- =============================================================================

def compress {α : Type} [BEq α] (l : List α) : List α :=
  match l with
  | [] => []
  | x :: xs =>
      let rec go (prev : α) (xs : List α) : List α :=
        match xs with
        | [] => [prev]
        | y :: ys =>
            if prev == y then
              go prev ys
            else
              prev :: go y ys
      go x xs


-- =============================================================================
-- P09 (**): Pack consecutive duplicates into sublists.
-- =============================================================================

partial def pack {α : Type} [BEq α] (l : List α) : List (List α) :=

  let rec takeSame (x : α) (xs : List α)
      (acc : List α) : List α × List α :=
    match xs with
    | [] => (myReverse acc, [])
    | y :: ys =>
        if x == y then
          takeSame x ys (y :: acc)
        else
          (myReverse acc, xs)

  match l with
  | [] => []
  | x :: xs =>
      let (group, rest) := takeSame x (x :: xs) []
      group :: pack rest


-- =============================================================================
-- P10 (**): Run-length encoding.
-- =============================================================================

partial def encode {α : Type} [BEq α] (l : List α) : List (Nat × α) :=
  let rec countSame (x : α) (xs : List α) : Nat :=
    match xs with
    | [] => 0
    | y :: ys =>
        if x == y then
          1 + countSame x ys
        else
          0

  let rec removeN (xs : List α) (n : Nat) : List α :=
    match n, xs with
    | 0, _ => xs
    | _, [] => []
    | n + 1, _ :: ys => removeN ys n

  match l with
  | [] => []
  | x :: _ =>
      let n := countSame x l
      (n, x) :: encode (removeN l n)


-- =============================================================================
-- P11 (**): Modified run-length encoding.
-- =============================================================================

partial def encodeModified {α : Type} [BEq α] (l : List α) : List (RLEItem α) :=

  let rec countSame (x : α) (xs : List α) : Nat :=
    match xs with
    | [] => 0
    | y :: ys =>
        if x == y then
          1 + countSame x ys
        else
          0

  let rec removeN (xs : List α) (n : Nat) : List α :=
    match n, xs with
    | 0, _ => xs
    | _, [] => []
    | n + 1, _ :: ys => removeN ys n

  match l with
  | [] => []
  | x :: _ =>
      let n := countSame x l

      if n == 1 then
        RLEItem.single x ::
          encodeModified (removeN l n)
      else
        RLEItem.run n x ::
          encodeModified (removeN l n)


-- =============================================================================
-- P12 (**): Decode a run-length encoded list.
-- =============================================================================

def decode {α : Type} (l : List (RLEItem α)) : List α :=

  let rec repeat' (x : α) (n : Nat) : List α :=
    match n with
    | 0 => []
    | n + 1 => x :: repeat' x n

  match l with
  | [] => []
  | RLEItem.single x :: xs =>
      x :: decode xs
  | RLEItem.run n x :: xs =>
      repeat' x n ++ decode xs


-- =============================================================================
-- P13 (**): Run-length encoding (direct solution).
-- =============================================================================

partial def encodeDirect {α : Type} [BEq α] (l : List α) : List (RLEItem α) :=

  let rec countSame (x : α) (xs : List α) : Nat :=
    match xs with
    | [] => 0
    | y :: ys =>
        if x == y then
          1 + countSame x ys
        else
          0

  let rec removeN (xs : List α) (n : Nat) : List α :=
    match n, xs with
    | 0, _ => xs
    | _, [] => []
    | n + 1, _ :: ys => removeN ys n

  match l with
  | [] => []
  | x :: _ =>
      let n := countSame x l

      let item :=
        if n == 1 then
          RLEItem.single x
        else
          RLEItem.run n x

      item :: encodeDirect (removeN l n)


-- =============================================================================
-- P14 (*): Duplicate the elements of a list.
-- =============================================================================

def dupli {α : Type} (l : List α) : List α :=
  match l with
  | [] => []
  | x :: xs =>
      x :: x :: dupli xs


-- =============================================================================
-- P15 (**): Replicate each element N times.
-- =============================================================================

def repli {α : Type} (l : List α) (n : Nat) : List α :=

  let rec repeat' (x : α) (n : Nat) : List α :=
    match n with
    | 0 => []
    | n + 1 => x :: repeat' x n

  match l with
  | [] => []
  | x :: xs =>
      repeat' x n ++ repli xs n


-- =============================================================================
-- P16 (**): Drop every N'th element.
-- =============================================================================

def dropEvery {α : Type} (l : List α) (n : Nat) : List α :=

  if n == 0 then
    l
  else
    let rec go (xs : List α) (count : Nat) : List α :=
      match xs with
      | [] => []
      | x :: rest =>
          if count == n then
            go rest 1
          else
            x :: go rest (count + 1)

    go l 1


-- =============================================================================
-- P17 (*): Split list into two parts.
-- =============================================================================

def split {α : Type} (l : List α) (n : Nat) : List α × List α :=
  match n, l with
  | 0, _ => ([], l)
  | _, [] => ([], [])
  | n + 1, x :: xs =>
      let (left, right) := split xs n
      (x :: left, right)


-- =============================================================================
-- P18 (**): Extract a slice (1-indexed, inclusive).
-- =============================================================================

def slice {α : Type} (l : List α) (s e : Nat) : List α :=

  let rec go (xs : List α) (start finish : Nat) : List α :=
    match xs, start, finish with
    | [], _, _ => []
    | _, _, 0 => []
    | x :: rest, 1, finish =>
        x :: go rest 1 (finish - 1)
    | _ :: rest, start, finish =>
        go rest (start - 1) finish

  if s == 0 then
    []
  else if s > e then
    []
  else
    go l s e


-- =============================================================================
-- P19 (**): Rotate list N places to the left.
-- =============================================================================

def rotate {α : Type} (l : List α) (n : Int) : List α :=

  let len := myLength l

  if len == 0 then
    []
  else
    let lenI : Int := Int.ofNat len

    let k : Int :=
      ((n % lenI) + lenI) % lenI

    let kNat := k.toNat

    let (left, right) := split l kNat

    right ++ left


-- =============================================================================
-- P20 (*): Remove K'th element.
-- Returns (new list, removed element).
-- =============================================================================

def removeAt {α : Type} (l : List α) (n : Nat) : List α × Option α :=
  match l, n with
  | [], _ => ([], none)
  | x :: xs, 1 => (xs, some x)
  | x :: xs, n + 1 =>
      let (rest, removed) := removeAt xs n
      (x :: rest, removed)
  | _, 0 => (l, none)


-- =============================================================================
-- P21 (*): Insert element at position i (1-indexed).
-- =============================================================================

def insertAt {α : Type} (e : α) (l : List α) (i : Nat) : List α :=
  match i, l with
  | 1, _ => e :: l
  | _, [] => [e]
  | i + 1, x :: xs =>
      x :: insertAt e xs i
  | 0, _ => e :: l


-- =============================================================================
-- P22 (*): Create list of integers in range s..e.
-- =============================================================================

partial def myRange (s e : Int) : List Int :=
  if s > e then
    []
  else
    s :: myRange (s + 1) e


-- =============================================================================
-- P23 (**): Randomly select X different elements.
-- =============================================================================

partial def rndSelect {α : Type} (l : List α) (x : Nat) : IO (List α) :=

  if x == 0 then
    pure []
  else
    match l with
    | [] => pure []
    | _ =>
        let n := myLength l

        let doSelect : IO (List α) := do
          let index ← IO.rand 0 (n - 1)
          let (newList, selected) := removeAt l (index + 1)

          match selected with
          | none => pure []
          | some value =>
              let rest ← rndSelect newList (x - 1)
              pure (value :: rest)

        doSelect


-- =============================================================================
-- P24 (*): Lotto: Draw X different numbers from 1..Y.
-- =============================================================================

partial def lottoSelect (x y : Nat) : IO (List Nat) :=
  rndSelect (List.range' 1 y) x


-- =============================================================================
-- P25 (*): Generate a random permutation.
-- =============================================================================

partial def rndPermu {α : Type} (l : List α) : IO (List α) :=
  rndSelect l (myLength l)


end A1
