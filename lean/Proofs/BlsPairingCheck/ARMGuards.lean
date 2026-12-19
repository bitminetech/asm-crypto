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


theorem Cursor.initial_effect (h : Cursor start l Route.initial.offset i n k s) (bound : n < 2^64) :
    Routed l start.pc i n k (if n = 0 then 516 else 228) s (runDecoded Route.initial.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num
  have z : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := word_eq bound 0 (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : n = 0
  all_goals simp (config := {decide := true}) [Route.ops,runDecoded,execInstWithSvc,State.advancePC,State.readReg64,
    RegFile.read,State.readReg,State.setPC,
    work,output,remn,cur,num,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

theorem Cursor.drain_effect (h : Cursor start l Route.drain.offset i n k s) (bound : k < 2^64) :
    Routed l start.pc i n k (if k = 0 then 516 else 432) s (runDecoded Route.drain.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num
  have z : BitVec.ofNat 64 k = 0#64 ↔ k = 0 := word_eq bound 0 (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : k = 0
  all_goals simp (config := {decide := true}) [Route.ops,runDecoded,execInstWithSvc,State.advancePC,State.readReg64,
    RegFile.read,State.readReg,State.setPC,
    work,output,remn,cur,num,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

theorem Cursor.restart_effect (h : Cursor start l Route.restart.offset i n k s) (bound : n < 2^64) :
    Routed l start.pc i n 0 (if n = 0 then 516 else 228) s (runDecoded Route.restart.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num
  have z : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := word_eq bound 0 (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : n = 0
  all_goals simp (config := {decide := true}) [Route.ops,runDecoded,execInstWithSvc,State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.readReg,State.setPC,reset,execMoveWide,State.writeReg,
    work,output,remn,cur,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

#print axioms Cursor.initial_effect
#print axioms Cursor.drain_effect
#print axioms Cursor.restart_effect

end Crypto.BlsPairingCheck.ARM64
