(* 1. Load the extraction plugin (Rocq 9.0+ syntax) *)
From Corelib Require Extraction.

(* 2. Define the constructive specification using a subset type `{ m : nat | ... }` *)
Theorem successor_spec : forall n : nat, { m : nat | m = S n }.
Proof.
  intros n.
  (* Provide the witness (S n) and prove it satisfies the property *)
  exists (S n).
  reflexivity.
Defined. (* IMPORTANT: Use Defined, not Qed, so the proof term stays transparent *)

(* 3. Inspect the extracted code in the Rocq toplevel *)
Extraction Language Haskell.
Extraction successor_spec.

(* 4. Or write it directly to a file *)
Extraction "successor" successor_spec.
