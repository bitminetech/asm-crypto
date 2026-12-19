import Proofs.BlsPairingCheck.RISCVCompareRun
import Proofs.BlsPairingCheck.Agreement

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

def firstNext (hit : Bool) : Nat := if hit then 374 else 400

def firstEvents (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations checkEnd s)

theorem first_limit (s : Crypto.RISCV64.CPU) : (firstEvents s).length ≤ 2 := by
  exact (by decide : 1 ≤ 2)

theorem Cursor.decide_first {hit : Bool} (h : Cursor start sc l 370 i n k s)
    (v : (s.reg 5 == 0#64) = hit) :
    let t := runDecoded checkEnd s
    Routed l start.pc i n k (firstNext hit) s t ∧ zeroFlag t = hit := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have pc := h.pc
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num v
  all_goals cases hit <;> simp at v
  all_goals refine ⟨⟨⟨?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [checkEnd,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,Crypto.RISCV64.Branch.taken,
    zeroFlag,firstNext,work,output,remn,cur,num,pc,BitVec.add_assoc,v]
  all_goals rfl

variable {hit : Bool}

theorem Cursor.first_read (h : Cursor start sc l 370 i n k s) (v : (s.reg 5 == 0#64) = hit) :
    let t := runDecoded checkEnd s
    Across start sc l i n k (firstNext hit) s (firstEvents s) t ∧ zeroFlag t = hit := by
  obtain ⟨eff,flag⟩ := h.decide_first v
  have grants : DataGrants checkEnd s := by
    exact ⟨rfl,trivial⟩
  have run : Path start sc s (firstEvents s) (runDecoded checkEnd s) :=
    fragment_exact h.active.placed h.active.perm comparison_checked.2.2 h.pc grants
  have imp : Impact l (stack start) (memory s) (memory (runDecoded checkEnd s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start sc l s (firstEvents s) (runDecoded checkEnd s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  exact ⟨⟨step,eff.same,h.advance step eff.pc eff.ptrs⟩,flag⟩

theorem Cursor.first_public (h : Related start other) (a : Cursor start sc l 370 i n k s) (b : Cursor other rc l 370 i n k t)
    (_p : (s.reg 5 == 0#64) = hit) (_d : (t.reg 5 == 0#64) = hit) :
    firstEvents s = firstEvents t := by
  have eq := Cursor.common h a b
  have pc := eq.1

  cases s
  cases t
  simp only at pc
  subst_vars
  rfl

#print axioms first_limit
#print axioms Cursor.decide_first
#print axioms Cursor.first_read
#print axioms Cursor.first_public

end Crypto.BlsPairingCheck.RISCV64
