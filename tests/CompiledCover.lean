import Cover.Check

/- The regular checker retries a refused call in the interpreter. Exercise the generated
functions directly so that a regression on valid input cannot hide behind that retry. -/
open Cert

private def exerciseCover : Option Unit := do
  -- One hidden variable, forced by a single clause. Dropping that clause is legal.
  let f ← (Read.data "[1,[[1]]]".toUTF8).toOption
  let d ← cover.start.untyped [f]
  let index ← cover.index.untyped [d]
  let drops ← (Read.data "[[0,0,[]]]".toUTF8).toOption
  let problem := Value.list #[f, .list #[]]
  let reduced ← cover.hideBlocked.untyped [index, problem, drops]
  guard (cover.hideBlocked.call [index, problem, drops] == some reduced)
  -- Witness [1] satisfies the clause. Its failure would require both 2 and -2.
  let u ← (Read.data "[[2,[[2],[-2]]],[[2],[-2],[]]]".toUTF8).toOption
  let why ← (Read.data "[[1,0,0,0],[2,0,0,0]]".toUTF8).toOption
  let witnesses ← (Read.data "[[1]]".toUTF8).toOption
  let args := [d, .int 0, .int 0, .bool false, .list #[], .int 0, witnesses, u, why, .int 2]
  let result ← cover.covered.untyped args
  guard (cover.covered.call args == some result)

#guard exerciseCover.isSome
