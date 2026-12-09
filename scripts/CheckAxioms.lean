import InvariantProjections
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

-- Check the transitive axioms of every public project declaration, including
-- definitions used to express the result. New declarations are covered by name.
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if `InvariantProjections |>.isPrefixOf name then
      let deps ← Lean.collectAxioms name
      let extra := deps.filter fun dep => !allowed.contains dep
      unless extra.isEmpty do
        throwError "{name} depends on unexpected axioms: {extra}"
      count := count + 1
  if count = 0 then throwError "No project declarations found"
  logInfo m!"Checked axiom dependencies of {count} declarations."
