import Proofs.BlsFp6MulVStandard.RISCVReturn

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length runDecoded run_append)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.BlsFp6MulV.RISCV64 (Phase)

def observation (s : CPU) : List (List Access) :=
  observations prepare s ++ observations [branch] (entered s) ++
    Crypto.BlsFp2MulNrStandard.RISCV64.trace (child s) ++
    phaseEvents .high (afterChild s) ++ phaseEvents .middle (afterHigh s) ++ phaseEvents .low (afterMiddle s) ++
    observations ((callerLeave 96).map Op.core) (afterCopy s)

structure Run (s : CPU) : Prop where
  path : Path s s (observation s) (complete s)
  child : ChildState s (afterChild s)
  rotation : Rotation s
  abi : ABI s

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
attribute [local irreducible] entered child afterChild afterHigh afterMiddle afterCopy complete

theorem run (s : CPU) (b : Boundary s) (i : Inputs s) (placed : Placed s s) (allowed : Permissions s s) : Run s := by
  have start := start_path s placed allowed
  have called := call_path s (start.keeps_placed placed)
  have front := start.append called
  obtain ⟨inside, c⟩ := child_effect s i (front.keeps_placed placed)
  have thru := front.append inside
  have afterPlaced := thru.keeps_placed placed
  have afterPerm := thru.keeps_permissions allowed
  have rotate := rotation_effect s b c afterPlaced afterPerm
  have ending := end_path (rotate.path.keeps_placed afterPlaced)
    (rotate.path.keeps_permissions afterPerm) rotate.cursor rotate.stack
  rw [← complete] at ending
  refine ⟨?_, c, rotate, serial_abi s b c rotate⟩
  simpa only [observation, List.append_assoc] using thru.append (rotate.path.append ending)

#print axioms run

end Crypto.BlsFp6MulVStandard.RISCV64
