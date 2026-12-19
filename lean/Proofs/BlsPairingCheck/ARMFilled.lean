import Proofs.BlsPairingCheck.ARMRouteTrace
import Proofs.BlsPairingCheck.Counter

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

theorem Cursor.filled_effect (h : Cursor start l Route.filled.offset i n k s) (bound : k < 2^64) :
    Routed l start.pc i n k (if k = 4 then 428 else 228) s (runDecoded Route.filled.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num
  have z : BitVec.ofNat 64 k = 4#64 ↔ k = 4 := word_eq bound 4 (by decide)
  have eq4 (v : Word) : v - 4#64 = 0#64 ↔ v = 4#64 := by
    constructor
    · intro h
      have add := congrArg (fun x : Word => x + 4#64) h
      simpa only [BitVec.sub_add_cancel,BitVec.zero_add] using add
    · intro h
      simp [h]
  have zero (x : Word) : (AddWithCarry64 x 0xfffffffffffffffb#64 true).2.z = (x == 4#64) := by
    change ((AddWithCarry64 x 0xfffffffffffffffb#64 true).1 == 0#64) = _
    have sub : (AddWithCarry64 x 0xfffffffffffffffb#64 true).1 = x - 4#64 :=
      addWithCarry64_sub x 4#64
    simp [sub,eq4]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : k = 4
  all_goals simp (config := {decide := true}) [Route.ops,full,runDecoded,execInstWithSvc,State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,execAddSubImm,evalAddSub,
    State.setPC,State.setPState,State.readReg,State.writeReg,ConditionHolds,zero,
    work,output,remn,cur,num,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

#print axioms Cursor.filled_effect

end Crypto.BlsPairingCheck.ARM64
