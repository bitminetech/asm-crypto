import Proofs.BlsPairingCheck.RISCVCompareCode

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

def checkEvents (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations checkStart s)

theorem compare_setup (p : Pointers l i n k s) (pc : s.pc = start.pc + 322#64) :
    let t := runDecoded checkStart s
    Preserved s t ∧ t.pc = start.pc + 344#64 ∧ memory t = memory s ∧
    Pointers l i n k t ∧ Comparing l (oneBase start.pc) 0 t := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := p
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num
  refine ⟨⟨?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [checkStart,compareOne,locate,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,
    word,differences,work,output,remn,cur,num,pc,oneBase,Layout.temp,BitVec.add_assoc]
  all_goals rfl

theorem check_limit (s : Crypto.RISCV64.CPU) : (checkEvents s).length ≤ 7 :=
  (by decide : 7 ≤ 7)

theorem check_public (pc : s.pc = t.pc) :
    checkEvents s = checkEvents t := by
  cases s
  cases t
  simp only at pc
  subst_vars
  rfl

theorem Cursor.start_check (h : Cursor start sc l 322 i n k s) :
    let t := runDecoded checkStart s
    Across start sc l i n k 344 s (checkEvents s) t ∧ Comparing l (oneBase start.pc) 0 t := by
  have eff := compare_setup (start := start) h.ptrs h.pc
  have grants : DataGrants checkStart s := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have run : Path start sc s (checkEvents s) (runDecoded checkStart s) :=
    fragment_exact h.active.placed h.active.perm comparison_checked.1 h.pc grants
  have imp : Impact l (stack start) (memory s) (memory (runDecoded checkStart s)) := by
    rw [eff.2.2.1]
    exact .refl _ _ _
  have step : Motion start sc l s (checkEvents s) (runDecoded checkStart s) :=
    ⟨run,h.active.advance run eff.1 imp.keeps,eff.1,imp⟩
  exact ⟨⟨step,eff.2.2.1,h.advance step eff.2.1 eff.2.2.2.1⟩,eff.2.2.2.2⟩

#print axioms compare_setup
#print axioms check_limit
#print axioms check_public
#print axioms Cursor.start_check

end Crypto.BlsPairingCheck.RISCV64
