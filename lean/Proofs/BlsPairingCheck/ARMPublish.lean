import Proofs.BlsPairingCheck.ARMProbeFlag

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)

theorem publish_checked : checkStraightLine program 1048 publish = true := by
  decide +kernel

theorem publish_effect (ptr : s.readReg64 .x21 = l.valid) (can : s.mem.canWrite l.valid 8 = true) :
    let t := runDecoded publish s
    Preserved s t ∧ t.pc = s.pc + 8#64 ∧
    memory t = (memory s).write64 l.valid (if zeroFlag s then 1 else 0) := by
  dsimp only
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at ptr
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [publish,runDecoded,execInstWithSvc,execCondSelect,
    ConditionHolds,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    State.writeReg,State.readReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    State.advancePC,State.setMem,Memory.writeSized,memory,BlsMillerLoop.ARM64.memory,
    ptr,can,zeroFlag,BitVec.add_assoc]
  all_goals cases s.pstate.z <;> simp

#print axioms publish_checked
#print axioms publish_effect

end Crypto.BlsPairingCheck.ARM64
