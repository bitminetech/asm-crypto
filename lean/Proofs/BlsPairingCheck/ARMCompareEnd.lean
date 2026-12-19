import Proofs.BlsPairingCheck.ARMCompareRun
import Proofs.BlsPairingCheck.Agreement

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

def firstNext (hit : Bool) : Nat := if hit then 640 else 1048

def firstEvents (s : Arm64.State) : Trace := decodedEvents checkEnd s

theorem first_limit (s : Arm64.State) : (firstEvents s).length ≤ 2 := by
  exact (by decide : 2 ≤ 2)

theorem Cursor.decide_first {hit : Bool} (h : Cursor start l 632 i n k s)
    (v : (s.readReg64 .x15 == 0#64) = hit) :
    let t := runDecoded checkEnd s
    Routed l start.pc i n k (firstNext hit) s t ∧ zeroFlag t = hit := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have pc := h.pc
  have zero (x : Word) : (AddWithCarry64 x 18446744073709551615#64 true).2.z = (x == 0#64) := by
    change ((AddWithCarry64 x 18446744073709551615#64 true).1 == 0#64) = _
    have sub : (AddWithCarry64 x 18446744073709551615#64 true).1 = x - 0#64 :=
      addWithCarry64_sub x 0#64
    simp [sub]
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num v
  all_goals cases hit
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [checkEnd,runDecoded,execInstWithSvc,State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,execAddSubImm,evalAddSub,
    State.setPC,State.setPState,State.readReg,State.writeReg,ConditionHolds,zero,
    zeroFlag,firstNext,work,output,remn,cur,num,pc,BitVec.add_assoc,v]
  all_goals rfl

variable {hit : Bool}

def firstShape (pc sp dest : Word) : Trace :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,dest,sp,sp,[]⟩]

theorem first_form (s : State) (p : Preserved s (runDecoded checkEnd s)) :
    firstEvents s = firstShape s.pc s.sp (runDecoded checkEnd s).pc := by
  have fixed := p.stack
  simp only [firstEvents,firstShape,checkEnd,decodedEvents,runDecoded,instructionObservation,dataAccesses] at fixed ⊢
  rw [fixed]
  rfl

theorem Cursor.first_read (h : Cursor start l 632 i n k s) (v : (s.readReg64 .x15 == 0#64) = hit) :
    let t := runDecoded checkEnd s
    Across start l i n k (firstNext hit) s (firstEvents s) t ∧ zeroFlag t = hit := by
  obtain ⟨eff,flag⟩ := h.decide_first v
  have run : Path start.pc s (firstEvents s) (runDecoded checkEnd s) :=
    fragment_exact (h.active.placed .wrapper) comparison_checked.2.2 h.pc (eff.fixed.live.trans h.active.live)
  have imp : Impact l (stack start) (memory s) (memory (runDecoded checkEnd s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start l s (firstEvents s) (runDecoded checkEnd s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  exact ⟨⟨step,eff.same,h.advance step eff.pc eff.ptrs⟩,flag⟩

theorem Cursor.first_public (h : Related start other) (a : Cursor start l 632 i n k s) (b : Cursor other l 632 i n k t)
    (p : (s.readReg64 .x15 == 0#64) = hit) (d : (t.readReg64 .x15 == 0#64) = hit) :
    firstEvents s = firstEvents t := by
  have eq := Cursor.common h a b
  have x := (a.decide_first p).1
  have y := (b.decide_first d).1
  rw [first_form s x.fixed,first_form t y.fixed,eq.1,eq.2,x.pc,y.pc,h.pc]

#print axioms first_limit
#print axioms Cursor.decide_first
#print axioms first_form
#print axioms Cursor.first_read
#print axioms Cursor.first_public

end Crypto.BlsPairingCheck.ARM64
