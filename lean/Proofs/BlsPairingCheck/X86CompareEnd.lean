import Proofs.BlsPairingCheck.X86CompareRun
import Proofs.BlsPairingCheck.Agreement

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

def firstNext (hit : Bool) : Nat := if hit then 1073 else 1547

def firstEvents (s : X86.Cpu) : Trace := observations checkEnd s

omit [FeatureProfile] in
theorem first_limit (s : X86.Cpu) : (firstEvents s).length ≤ 2 := by
  exact (by decide : 2 ≤ 2)

theorem Cursor.decide_first {hit : Bool} (h : Cursor start auth l 1064 i n k s)
    (v : (s.regs.get .rax == 0#64) = hit) :
    let t := execute checkEnd s
    Routed l start.rip i n k (firstNext hit) s t ∧ zeroFlag t = hit := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have pc := h.pc
  all_goals have live := h.active.live
  all_goals have safe := h.active.publish_target
  all_goals simp only [checkEnd,test,execute,List.foldl_cons,List.foldl_nil]
  all_goals rw [step_test_reg_reg .q .rax .rax live]
  all_goals rw [step_jcc _ _ (by exact live) (fun _ => by simpa [BitVec.add_assoc,pc] using safe)]
  all_goals cases hit
  all_goals refine ⟨⟨⟨?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,Value.trunc_q,
    zeroFlag,firstNext,work,output,remn,cur,num,pc,BitVec.add_assoc,v]
  all_goals rfl

variable {hit : Bool}

theorem Cursor.first_read (h : Cursor start auth l 1064 i n k s) (v : (s.regs.get .rax == 0#64) = hit) :
    let t := execute checkEnd s
    Across start auth l i n k (firstNext hit) s (firstEvents s) t ∧ zeroFlag t = hit := by
  obtain ⟨eff,flag⟩ := h.decide_first v
  have grants : Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth checkEnd s := by
    exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have run : Path start auth s (firstEvents s) (execute checkEnd s) :=
    .wrapper (scalar_observations comparison_checked.2.2 h.pc grants (eff.fixed.live.trans h.active.live) h.active.placed)
  have imp : Impact l (stack start) (memory s) (memory (execute checkEnd s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start auth l s (firstEvents s) (execute checkEnd s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  exact ⟨⟨step,eff.same,h.advance step eff.pc eff.ptrs⟩,flag⟩

theorem Cursor.first_public (h : Related start other) (a : Cursor start auth l 1064 i n k s) (b : Cursor other rights l 1064 i n k t)
    (_p : (s.regs.get .rax == 0#64) = hit) (_d : (t.regs.get .rax == 0#64) = hit) :
    firstEvents s = firstEvents t := by
  have eq := Cursor.common h a b
  have pc := eq.1
  have ls := a.active.live
  have lt := b.active.live
  cases s
  cases t
  simp only at pc ls lt
  subst_vars
  rfl

#print axioms first_limit
#print axioms Cursor.decide_first
#print axioms Cursor.first_read
#print axioms Cursor.first_public

end Crypto.BlsPairingCheck.X86_64
