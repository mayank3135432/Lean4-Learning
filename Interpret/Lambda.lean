/-  e ::= x ∣ λ x . e ∣ e e , {\displaystyle e::=x\mid \lambda x{\text{.}}e\mid e\,e,} -/
inductive Term : Type where
|   var (s : String)
|   func (x : String) (body : Term)
|   apply (t : Term) (s : Term)
