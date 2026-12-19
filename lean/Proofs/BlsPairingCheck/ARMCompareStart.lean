import Proofs.BlsPairingCheck.ARMCompareCode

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

def checkEvents (s : Arm64.State) : Trace := decodedEvents checkStart s

theorem compare_setup (p : Pointers l i n k s) (pc : s.pc = start.pc + 540#64) :
    let t := runDecoded checkStart s
    Preserved s t ∧ t.pc = start.pc + 560#64 ∧ memory t = memory s ∧
    Pointers l i n k t ∧ Comparing l (oneBase start.pc) 0 t := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := p
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [checkStart,compareOne,addImm,runDecoded,execInstWithSvc,State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,evalAddSub,State.readReg,State.writeReg,execMoveWide,addWithCarry64_add,
    word,differences,work,output,remn,cur,num,pc,oneBase,Layout.temp,BitVec.add_assoc]
  all_goals rfl

theorem check_limit (s : Arm64.State) : (checkEvents s).length ≤ 7 :=
  (by decide : 5 ≤ 7)

theorem check_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    checkEvents s = checkEvents t := by
  simp (config := {decide := true}) [checkEvents,checkStart,compareOne,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,addImm,evalAddSub,execMoveWide,
    State.advancePC,State.writeReg,State.writeReg64,sp,pc]

theorem Cursor.start_check (h : Cursor start l 540 i n k s) :
    let t := runDecoded checkStart s
    Across start l i n k 560 s (checkEvents s) t ∧ Comparing l (oneBase start.pc) 0 t := by
  have eff := compare_setup (start := start) h.ptrs h.pc
  have run : Path start.pc s (checkEvents s) (runDecoded checkStart s) :=
    fragment_exact (h.active.placed .wrapper) comparison_checked.1 h.pc (eff.1.live.trans h.active.live)
  have imp : Impact l (stack start) (memory s) (memory (runDecoded checkStart s)) := by
    rw [eff.2.2.1]
    exact .refl _ _ _
  have step : Motion start l s (checkEvents s) (runDecoded checkStart s) :=
    ⟨run,h.active.advance run eff.1 imp.keeps,eff.1,imp⟩
  exact ⟨⟨step,eff.2.2.1,h.advance step eff.2.1 eff.2.2.2.1⟩,eff.2.2.2.2⟩

#print axioms compare_setup
#print axioms check_limit
#print axioms check_public
#print axioms Cursor.start_check

end Crypto.BlsPairingCheck.ARM64
