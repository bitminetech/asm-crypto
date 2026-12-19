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

theorem Cursor.consume_effect (h : Cursor start l Route.consume.offset i (n+1) k s) (bound : n < 2^64) :
    Routed l start.pc (i+1) n k (if n = 0 then 428 else 420) s (runDecoded Route.consume.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num
  have z : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := word_eq bound 0 (by decide)
  have sub (x : Word) : (AddWithCarry64 x 0xfffffffffffffffe#64 true).1 = x - 1#64 :=
    addWithCarry64_sub x 1#64
  have zero (x : Word) : (AddWithCarry64 x 0xfffffffffffffffe#64 true).2.z = (x - 1#64 == 0#64) := by
    change ((AddWithCarry64 x 0xfffffffffffffffe#64 true).1 == 0#64) = _
    rw [sub]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : n = 0
  all_goals simp (config := {decide := true}) [Route.ops,bump,addImm,runDecoded,execInstWithSvc,State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,execAddSubImm,evalAddSub,
    State.setPC,State.setPState,State.readReg,State.writeReg,addWithCarry64_add,ConditionHolds,sub,zero,
    work,output,remn,cur,num,pos,BitVec.add_assoc,Layout.next_pair,dec_remaining,z,hn]
  all_goals try rfl

#print axioms Cursor.consume_effect

end Crypto.BlsPairingCheck.ARM64
