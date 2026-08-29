-- 1. Helper function to check if `n` has any divisor in the range [2, d]
def hasDivisor (n : Nat) (d : Nat) : Bool :=
  match d with
  | 0 => false
  | 1 => false
  | d' + 1 =>
    if n % (d' + 1) == 0 then true
    else hasDivisor n d'

-- 2. Boolean function to check if a number is prime
def isPrime (n : Nat) : Bool :=
  if n ≤ 1 then false
  else not (hasDivisor n (n - 1))

-- 3. Define the proposition Nat.Prime using the boolean checker
def Nat.Prime (n : Nat) : Prop :=
  isPrime n = true

-- 4. Explicitly construct the Decidable instance
instance (n : Nat) : Decidable (Nat.Prime n) :=
  match h : isPrime n with
  | true  => isTrue h
  | false => isFalse (by
      intro h_prime  -- h_prime : isPrime n = true
      unfold Nat.Prime at h_prime
      rw [h] at h_prime
      contradiction)



/-
fun prodprimes(n) =
if n=1
then 1
else if isprime(n) then n*prodprimes(n-1)
else prodprimes (n-1)
-/
/-
def Nat.Prime (n : Nat) : Prop := match n with
|   0 => False
|   1 => False
|   n =>  -/

def prodprimes (n : Nat) :=
    if h : n ≤ 1 then n
    else if n.Prime then n * prodprimes (n - 1)
    else prodprimes (n - 1)
#reduce prodprimes


def prodprimes' (n : Nat) :=
    if h : n ≤ 1 then n
    else if isPrime n then n * prodprimes' (n - 1)
    else prodprimes (n - 1)

#reduce prodprimes'
