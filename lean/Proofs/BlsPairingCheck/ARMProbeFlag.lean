import Proofs.BlsPairingCheck.ARMProbeLoop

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
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)


def zeroFlag (s : Arm64.State) : Bool := s.pstate.z

def endEvents (q : Probe) (s : Arm64.State) : Trace := decodedEvents (probeFinish q) s

theorem end_limit (q : Probe) (s : Arm64.State) : (endEvents q s).length ≤ 2 := by
  cases q
  · exact (by decide : 2 ≤ 2)
  · exact (by decide : 2 ≤ 2)
  · exact (by decide : 1 ≤ 2)

theorem Cursor.decide_probe {hit : Bool} (h : Cursor start l (compareAt q) i n k s)
    (v : (s.readReg64 .x9 == 0#64) = hit) :
    let t := runDecoded (probeFinish q) s
    Routed l start.pc i n k (probeNext q hit) s t ∧ zeroFlag t = hit := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have pc := h.pc
  have zero (x : Word) : (AddWithCarry64 x 18446744073709551615#64 true).2.z = (x == 0#64) := by
    change ((AddWithCarry64 x 18446744073709551615#64 true).1 == 0#64) = _
    have sub : (AddWithCarry64 x 18446744073709551615#64 true).1 = x - 0#64 :=
      addWithCarry64_sub x 0#64
    simp [sub]
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num v
  cases q <;> simp only [compareAt] at pc
  all_goals cases hit
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [probeFinish,runDecoded,execInstWithSvc,State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,execAddSubImm,evalAddSub,
    State.setPC,State.setPState,State.readReg,State.writeReg,ConditionHolds,zero,
    zeroFlag,probeNext,work,output,remn,cur,num,pc,BitVec.add_assoc,v]
  all_goals rfl

#print axioms end_limit
#print axioms Cursor.decide_probe

end Crypto.BlsPairingCheck.ARM64
