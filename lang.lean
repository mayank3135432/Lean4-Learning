inductive Term
| var : String → Term
| nat : Nat → Term
| add : Term → Term → Term
| mul : Term → Term → Term
| eq  : Term → Term → Term
| le  : Term → Term → Term

inductive Value
| nat : Nat
| bool : Bool
