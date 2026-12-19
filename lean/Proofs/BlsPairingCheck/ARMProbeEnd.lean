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
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)


variable {hit : Bool}

def endShape (q : Probe) (pc sp dest : Word) : Trace :=
  match q with
  | .tail => [⟨pc,dest,sp,sp,[]⟩]
  | _ => [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,dest,sp,sp,[]⟩]

theorem end_form (q : Probe) (s : State) (p : Preserved s (runDecoded (probeFinish q) s)) :
    endEvents q s = endShape q s.pc s.sp (runDecoded (probeFinish q) s).pc := by
  have fixed := p.stack
  cases q <;> simp only [endEvents,endShape,probeFinish,List.cons_append,List.nil_append,
    decodedEvents,runDecoded,instructionObservation,dataAccesses] at fixed ⊢
  all_goals rw [fixed]
  all_goals rfl

theorem Cursor.end_read (h : Cursor start l (compareAt q) i n k s) (v : (s.readReg64 .x9 == 0#64) = hit) :
    let t := runDecoded (probeFinish q) s
    Across start l i n k (probeNext q hit) s (endEvents q s) t ∧ zeroFlag t = hit := by
  obtain ⟨eff,flag⟩ := h.decide_probe v
  have run : Path start.pc s (endEvents q s) (runDecoded (probeFinish q) s) :=
    fragment_exact (h.active.placed .wrapper) (probe_checked q).2.2 h.pc (eff.fixed.live.trans h.active.live)
  have imp : Impact l (stack start) (memory s) (memory (runDecoded (probeFinish q) s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start l s (endEvents q s) (runDecoded (probeFinish q) s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  exact ⟨⟨step,eff.same,h.advance step eff.pc eff.ptrs⟩,flag⟩

theorem Cursor.end_public (h : Related start other) (a : Cursor start l (compareAt q) i n k s) (b : Cursor other l (compareAt q) i n k t)
    (p : (s.readReg64 .x9 == 0#64) = hit) (d : (t.readReg64 .x9 == 0#64) = hit) :
    endEvents q s = endEvents q t := by
  have eq := Cursor.common h a b
  have x := (a.decide_probe p).1
  have y := (b.decide_probe d).1
  rw [end_form q s x.fixed,end_form q t y.fixed,eq.1,eq.2,x.pc,y.pc,h.pc]

#print axioms end_form
#print axioms Cursor.end_read
#print axioms Cursor.end_public

end Crypto.BlsPairingCheck.ARM64
