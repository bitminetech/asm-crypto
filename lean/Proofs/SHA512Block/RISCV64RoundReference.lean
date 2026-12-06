import Proofs.SHA512Block.RISCV64RoundLoop

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Reference.SHA512Block (State Block round compress messageSchedule roundConstant)

private def memoryRound (start : ReadCursor) (s : State) (i : Nat) : State :=
  let here := RoundCursor.atWords start i
  round (here.memory.read64 here.message) (here.memory.read64 here.table) s

theorem groupReference_fold (start : ReadCursor) (init : State) (n : Nat) :
    groupReference start init n =
      (List.finRange n).foldl (fun s i => memoryRound start s i.val) init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons,
      List.foldl_nil, Fin.val_castSucc, Fin.val_last, ← ih]
    rfl

/-- The loop starts with the assembled message schedule and the FIPS constants
already in memory. Feed-forward remains a separate memory-writing phase. -/
theorem eighty_rounds_reference (s : CPU) (block : Block) (count : s.reg 26#5 = 10#64)
    (schedule : ∀ i : Fin 80, s.mem.read64 (s.reg 25#5 + wordOffset i.val) =
      (messageSchedule block)[i.val]!)
    (table : ∀ i : Fin 80, s.mem.read64 (s.reg 24#5 + wordOffset i.val) = roundConstant i) :
    (workingState s).addWords (workingState (runGroups 10 s)) =
      compress block (workingState s) := by
  rw [(runGroups_effect 10 s (by decide) count).2.1, groupReference_fold]
  have one : (fun state (i : Fin 80) => memoryRound (cursor s) state i.val) =
      (fun state i => round (messageSchedule block)[i.val]! (roundConstant i) state) := by
    funext state i
    simp only [memoryRound, RoundCursor.atWords, cursor, schedule i, table i]
  rw [one]
  rfl

end Crypto.SHA512Block.RISCV64
