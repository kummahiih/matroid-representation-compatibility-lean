import Lean
import MatroidCompatibility

/-!
Run from the root with lake env lean checks/Audit.lean. Count theorems
by their defining module, so private names and generated proofs count too.
The replay script compares the imported modules with the sources on disk.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`MatroidCompatibility).isPrefixOf mod do continue
    let mut proofs : Nat := 0
    for name in data.constNames do
      let some decl := env.find? name | throwError "missing declaration {name}"
      if decl.isAxiom then throwError "local axiom {name}"
      unless decl.isTheorem do continue
      proofs := proofs + 1
      for ax in ← collectAxioms name do
        unless #[`Classical.choice, `Quot.sound, `propext].contains ax do
          throwError "forbidden dependency {ax} in {name}"
        used := used.insert ax
    logInfo m!"MODULE {mod} {proofs}"
    total := total + proofs
  if total == 0 then throwError "no project theorems"
  logInfo m!"PASS {total} theorem declarations. Axioms used {used.toList}"
