import LeanChecker.Replay

/-! Replay the registered claims in an empty kernel. The import environment
    supplies declaration data only. Lean's pinned replay checks declarations
    and compares constructors and recursors with the kernel-generated ones. -/

open Lean
open Lean.Environment.Replay'

private unsafe def replayClaims (moduleSpec : String) (claims : List Name) : IO Unit :=
  let imports := (moduleSpec.splitOn "+").map (fun m => { module := m.toName }) |>.toArray
  withImportModules imports {} fun source => do
    let newConstants := source.constants.map₁
    let mut remaining : NameSet := {}
    for (name, info) in newConstants.toList do
      if info.isUnsafe || info.isPartial then
        continue
      if let .axiomInfo _ := info then
        unless name ∈ [``propext, ``Classical.choice, ``Quot.sound] do
          continue
      remaining := remaining.insert name
    for claim in claims do
      unless remaining.contains claim do
        throw <| IO.userError s!"audited declaration '{claim}' is missing or inadmissible"
    IO.eprintln s!"Replaying {claims.length} audited declarations and their dependencies in a fresh kernel"
    let empty ← mkEmptyEnvironment
    let (_, checked) ← StateRefT'.run (s := { env := empty.toKernelEnv, remaining }) do
      ReaderT.run (r := { newConstants }) do
        -- These two types are used by the kernel's primitive literal nodes.
        replayConstant ``Nat
        replayConstant ``String
        for claim in claims do
          replayConstant claim
        checkPostponedConstructors
        checkPostponedRecursors
    for claim in claims do
      unless (checked.env.find? claim).isSome do
        throw <| IO.userError s!"audited declaration '{claim}' was not replayed"
      IO.println s!"KERNEL PASS {claim}"

unsafe def main (args : List String) : IO Unit := do
  let moduleName :: claims := args
    | throw <| IO.userError "usage: ReplayEqual.lean MODULE DECLARATION..."
  if claims.isEmpty then
    throw <| IO.userError "at least one audited declaration is required"
  initSearchPath (← findSysroot)
  replayClaims moduleName (claims.map String.toName)
