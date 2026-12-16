import Proofs.KzgQuotientInDomain.ARMOperations
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Kzg.QuotientInDomain.ARM64
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

open Crypto.ARM64.Imported
open Arm64 (State Instr)

private theorem carry (x : BitVec 64) :
    (Arm64.AddWithCarry64 x 18446744073709547519#64 true).2.c = decide (4096 ≤ x.toNat) :=
  carry64_sub_ge x 4096#64

theorem next_effect (s : State) :
    let i := s.readReg64 .x26 + 1#64
    runDecoded next s =
      ((s.writeReg64 .x26 i).setPState (Arm64.AddWithCarry64 i (~~~4096#64) true).2).setPC
        (s.pc + if i < 4096#64 then (-32#64) else 12#64) := by
  rw [next_bytes]
  simp (config := {decide := true}) [nextOps,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,addWithCarry64_add,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write,
    State.setPC,State.advancePC,Arm64.ConditionHolds,carry,BitVec.add_assoc,BitVec.lt_def]
  split <;> rfl

theorem advance_effect (s : State) :
    let i := s.readReg64 .x26 + 1#64
    runDecoded advance s =
      ((s.writeReg64 .x26 i).setPState (Arm64.AddWithCarry64 i (~~~4096#64) true).2).setPC
        (s.pc + if i < 4096#64 then (-92#64) else 12#64) := by
  rw [advance_bytes]
  simp (config := {decide := true}) [advanceOps,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,addWithCarry64_add,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write,
    State.setPC,State.advancePC,Arm64.ConditionHolds,carry,BitVec.add_assoc,BitVec.lt_def]
  split <;> rfl

end Crypto.Kzg.QuotientInDomain.ARM64
