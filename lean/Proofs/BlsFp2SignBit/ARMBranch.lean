import Proofs.BlsFpCanonical.ARMEntry
import Proofs.BlsFpCanonical.ARMPrepared

namespace Crypto.BlsFp2SignBit.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.BlsFpCanonical.ARM64 (branch_reg)

def markCall (s : State) (resume target : BitVec 64) : State := (s.writeReg64 .lr resume).setPC target

structure BranchFields (s : State) (resume target : BitVec 64) : Prop where
  pc : (markCall s resume target).pc = target
  sp : (markCall s resume target).sp = s.sp
  link : (markCall s resume target).readReg64 .lr = resume
  status : (markCall s resume target).status = s.status
  mem : (markCall s resume target).mem = s.mem
  reg (r : BitVec 5) (distinct : r ≠ 30#5) : (markCall s resume target).readReg64 (.gpr r) = s.readReg64 (.gpr r)

theorem mark_call (s : State) (resume target : BitVec 64) : BranchFields s resume target := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, fun r different => branch_reg s target resume r different⟩
  simp [markCall, State.setPC, State.readReg64, State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]

end Crypto.BlsFp2SignBit.ARM64
