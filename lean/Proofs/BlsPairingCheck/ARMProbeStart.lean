import Proofs.BlsPairingCheck.ARMProbeCode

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

structure Reading (q : Probe) (l : Layout) (i j : Nat) (s : Arm64.State) : Prop where
  addr : s.readReg64 .x12 = word (q.base l i) j
  value : s.readReg64 .x9 = reduceWords (memory s) (q.base l i) j

def setupEvents (q : Probe) (s : Arm64.State) : Trace := decodedEvents (probeStart q) s

theorem setup_zero (q : Probe) (p : Pointers l i n k s)
    (pc : s.pc = start.pc + BitVec.ofNat 64 (probeAt q)) :
    let t := runDecoded (probeStart q) s
    Preserved s t ∧ t.pc = start.pc + BitVec.ofNat 64 (readAt q) ∧ memory t = memory s ∧
    Pointers l i n k t ∧ Reading q l i 0 t := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := p
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num
  cases q <;> simp only [probeAt] at pc
  all_goals refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [probeStart,zero,addImm,runDecoded,execInstWithSvc,State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,execAddSubImm,evalAddSub,State.readReg,State.writeReg,execMoveWide,addWithCarry64_add,
    word,reduceWords,work,output,remn,cur,num,pc,Probe.base,readAt,BitVec.add_assoc]
  all_goals rfl

theorem setup_bound (q : Probe) (s : Arm64.State) :
    (setupEvents q s).length ≤ 3 := by
  cases q <;> exact (by decide : 2 ≤ 3)

theorem setup_public (q : Probe) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    setupEvents q s = setupEvents q t := by
  cases q <;> simp (config := {decide := true}) [setupEvents,probeStart,zero,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,addImm,execAddSubImm,evalAddSub,execMoveWide,
    State.advancePC,State.writeReg,State.writeReg64,sp,pc]

theorem Cursor.start_read (h : Cursor start l (probeAt q) i n k s) :
    let t := runDecoded (probeStart q) s
    Across start l i n k (readAt q) s (setupEvents q s) t ∧ Reading q l i 0 t := by
  have eff := setup_zero q h.ptrs h.pc
  have run : Path start.pc s (setupEvents q s) (runDecoded (probeStart q) s) :=
    fragment_exact (h.active.placed .wrapper) (probe_checked q).1 h.pc (eff.1.live.trans h.active.live)
  have imp : Impact l (stack start) (memory s) (memory (runDecoded (probeStart q) s)) := by
    rw [eff.2.2.1]
    exact .refl _ _ _
  have step : Motion start l s (setupEvents q s) (runDecoded (probeStart q) s) :=
    ⟨run,h.active.advance run eff.1 imp.keeps,eff.1,imp⟩
  exact ⟨⟨step,eff.2.2.1,h.advance step eff.2.1 eff.2.2.2.1⟩,eff.2.2.2.2⟩

#print axioms setup_zero
#print axioms setup_bound
#print axioms setup_public
#print axioms Cursor.start_read

end Crypto.BlsPairingCheck.ARM64
