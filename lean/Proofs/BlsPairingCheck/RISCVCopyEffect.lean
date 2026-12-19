import Proofs.BlsPairingCheck.RISCVCopyReplay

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

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}
open Crypto.RISCV64 (Branch)

structure CopiedWord (l : Layout) (base : Word) (i n k j : Nat) (s t : Crypto.RISCV64.CPU) : Prop where
  fixed : Preserved s t
  wrote : memory t = BlsPairingCheck.transfer l (memory s) j
  ptrs : Pointers l i n k t
  pc : t.pc = base + BitVec.ofNat 64 (copyAt (j+1))
  idx : Index l (j+1) t

theorem Cursor.move_word (h : Cursor start sc l 274 i n k s) (idx : Index l j s) (hj : j < 72) :
    CopiedWord l start.pc i n k j s (runDecoded wordCode s) := by
  obtain ⟨mem,src,dst,num,pc⟩ := word_effect s
  have p := h.ptrs
  rw [idx.src,idx.dst] at mem
  rw [idx.src,word_next] at src
  rw [idx.dst,word_next] at dst
  have count : BitVec.ofNat 64 (72-j) = 1#64 ↔ j+1 = 72 := by
    rw [word_eq (by omega) 1 (by decide)]
    omega
  rw [idx.amount,show 72-j = 72-(j+1)+1 by omega,dec_remaining] at num
  have stable (r : Crypto.RISCV64.Reg) (a : r ≠ 7#5) (b : r ≠ 28#5) (c : r ≠ 29#5) (d : r ≠ 30#5) :=
    word_reg s r a b c d
  refine ⟨⟨?_,?_,?_⟩,mem,⟨?_,?_,?_,?_,?_⟩,?_,⟨src,dst,num⟩⟩
  all_goals try rw [stable _ (by decide) (by decide) (by decide) (by decide)]
  all_goals first | exact p.work | exact p.output | exact p.remaining | exact p.current | exact p.count | skip
  rw [pc,h.pc,idx.amount]
  by_cases last : j+1 = 72 <;> simp only [copyAt,count,last,if_true,if_false,BitVec.add_assoc]
  rfl

#print axioms Cursor.move_word

end Crypto.BlsPairingCheck.RISCV64
