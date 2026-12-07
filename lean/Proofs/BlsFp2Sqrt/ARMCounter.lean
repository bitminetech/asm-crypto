import Proofs.BlsFp2Sqrt.ARMLoopCode
import Proofs.HMACSHA256.ARM64Guard

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.ChaCha20.ARM64 (execute)

def tail (displacement : Word) : List Arm64.Instr := [decrement, repeatLoop displacement]

theorem decrement_state (s : State) :
    execute decrement s = (s.writeReg64 .x16 (s.readReg64 .x16 - 1#64)).advancePC := by
  have exactSub (x : Word) : (Arm64.AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := by
    have same : BitVec.setWidth 64 (1#65 + ((18446744073709551614#65) +
        BitVec.setWidth 65 x)) = x - 1#64 := by
      rw [BitVec.sub_eq_add_neg]
      bv_decide
    simp [Arm64.AddWithCarry64, same]
  simp [execute, decrement, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, exactSub]

theorem branch_state (disp : Word) (s : State) :
    execute (repeatLoop disp) s =
      s.setPC (s.pc + if s.readReg64 .x16 = 0#64 then 4#64 else disp) := by
  by_cases zero : s.readReg64 .x16 = 0#64
  all_goals simp [execute, repeatLoop, Arm64.execInstWithSvc, Arm64.State.readReg,
    Arm64.State.advancePC, zero] <;> rfl

theorem tail_state (disp : Word) (s : State) :
    runDecoded (tail disp) s =
      (s.writeReg64 .x16 (s.readReg64 .x16 - 1#64)).setPC
        (s.pc + if s.readReg64 .x16 = 1#64 then 8#64 else 4#64 + disp) := by
  change execute (repeatLoop disp) (execute decrement s) = _
  rw [branch_state, decrement_state]
  have counter (x : Word) : x + 18446744073709551615#64 = 0#64 ↔ x = 1#64 := by bv_decide
  simp [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setPC, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, counter]
  split <;> rfl

end Crypto.BlsFp2Sqrt.ARM64
