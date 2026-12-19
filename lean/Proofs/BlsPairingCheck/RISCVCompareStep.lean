import Proofs.BlsPairingCheck.RISCVCompareStart

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

set_option maxHeartbeats 450000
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

structure Compared (l : Layout) (i n k : Nat) (s t : Crypto.RISCV64.CPU) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l i n k t
  pc : t.pc = if s.reg 7 = 1#64 then s.pc + 26#64 else s.pc
  left : t.reg 29 = s.reg 29 + 8#64
  right : t.reg 30 = s.reg 30 + 8#64
  result : t.reg 5 = (s.reg 5 ||| ((memory s).read64 (s.reg 29) ^^^ (memory s).read64 (s.reg 30)))
  count : t.reg 7 = s.reg 7 - 1#64

theorem compare_step (p : Pointers l i n k s) :
    Compared l i n k s (runDecoded compareWord s) := by
  have dec (v : Word) : v + 18446744073709551615#64 = v - 1#64 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  have last (v : Word) : v - 1#64 = 0#64 ↔ v = 1#64 := by
    constructor
    · intro h
      have add := congrArg (fun x : Word => x + 1#64) h
      simpa only [BitVec.sub_add_cancel,BitVec.zero_add] using add
    · intro h
      simp [h]
  let u := runDecoded (compareWord.take 7) s
  have eq : runDecoded compareWord s = (scalar (.branch .ne 7 0 (-22#64)) 4).step u := rfl
  have tested : u.reg 7 = 0#64 ↔ s.reg 7 = 1#64 := by
    have sub : u.reg 7 = s.reg 7 - 1#64 := by
      simp (config := {decide := true}) [u,runDecoded,compareWord,scalar_step,Instruction.step,
        CPU.reg,CPU.advance,CPU.put,dec]
    rw [sub,last]
  have act (z : CPU) : (scalar (.branch .ne 7 0 (-22#64)) 4).step z =
      {z with pc := if z.reg 7 = 0#64 then z.pc+4#64 else z.pc+(-22#64)} := by
    by_cases test : z.reg 7#5 = 0#64 <;> simp [scalar_step,Instruction.step,Crypto.RISCV64.Branch.taken,
      show z.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero z,CPU.advance,test]
  rw [eq,act]
  simp only [tested]
  obtain ⟨work,output,remn,cur,num⟩ := p
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num
  refine ⟨⟨?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [u,compareWord,runDecoded,scalar_step,Instruction.step,
    Width.load,CPU.reg,CPU.put,CPU.advance,dec,
    work,output,remn,cur,num,memory,BlsMillerLoop.RISCV64.memory,BitVec.add_assoc]

theorem Comparing.next (h : Comparing l a j s) (e : Compared l i n k s t)
    (fit : j < 6) : Comparing l a (j+1) t := by
  constructor
  · rw [e.left,h.left]
    exact word_next _ _
  · rw [e.right,h.right]
    exact word_next _ _
  · rw [e.result,h.value,h.left,h.right,e.same]
    rfl
  · rw [e.count,h.count,show 6-j = 6-(j+1)+1 by omega,dec_remaining]

#print axioms compare_step
#print axioms Comparing.next

end Crypto.BlsPairingCheck.RISCV64
