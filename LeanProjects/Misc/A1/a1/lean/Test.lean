-- Your own tests for the Lean component, the counterpart of racket/test.rkt.
--
--   cd lean
--   lake build A1        -- compile your solutions
--   lake env lean Test.lean
--
-- `#guard` reports an error unless the expression evaluates to `true`, so a
-- file that elaborates without complaint is a file whose tests all passed.

import A1

open A1

#guard myLast ["a", "b", "c"] == some "c"
