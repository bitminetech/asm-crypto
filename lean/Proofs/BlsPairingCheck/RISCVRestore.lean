import Proofs.BlsPairingCheck.RISCVReload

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
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.RISCV64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.BlsMillerLoop.RISCV64 (Reads)

structure Outcome (s u : CPU) (xs : List Pair) : Prop where
  link : u.pc = s.reg 1
  stack : u.reg 2 = s.reg 2
  saved : ∀ i : Fin 13, u.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : u.reg 3 = s.reg 3 ∧ u.reg 4 = s.reg 4
  value : (memory u).read64 (buffers s).valid = if reference xs then 1 else 0
  frame : Preserves (buffers s) (RISCV64.stack s).full (memory s) (memory u)

theorem BeforeReturn.outcome (h : BeforeReturn s sc t xs) (r : Restored s t u) : Outcome s u xs := by
  have mem : memory u = memory t := by unfold memory BlsMillerLoop.RISCV64.memory;rw [r.mem]
  exact ⟨r.link,r.stack,r.saved,r.platform,
    by rw [mem];exact h.value,by rw [mem];exact h.outside⟩

theorem BeforeReturn.restore (a : ExitData s) (h : BeforeReturn s sc t xs) :
    Restored s t (released t) := by
  obtain ⟨mem,sp,pc,gp,tp⟩ := BlsMillerLoop.RISCV64.release_effect t
  have saved (i : Fin 13) := (BlsMillerLoop.RISCV64.reload t i).trans (h.word i)
  refine ⟨?_,?_,saved,⟨gp.trans h.s3,tp.trans h.s4⟩,mem⟩
  · have link : (released t).reg 1 = s.reg 1 := saved 0
    change (released t).pc = (released t).reg 1 &&& ~~~1#64 at pc
    rw [pc,link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ a.link
  · change (released t).reg 2 = t.reg 2 + 112#64 at sp
    rw [sp,h.active.top];exact BitVec.sub_add_cancel _ _

theorem BeforeReturn.releasePath (h : BeforeReturn s sc t xs) (a : ExitData s) :
    Path s sc t (releaseEvents t) (released t) ∧ Outcome s (released t) xs := by
  have restored := h.restore a
  refine ⟨?_,h.outcome restored⟩
  have grants : DataGrants release t := BlsMillerLoop.RISCV64.release_grants h.reads
  exact fragment_exact h.active.placed h.active.perm release_checked h.pos grants

theorem BeforeReturn.public (same : Related start other)
    (a : BeforeReturn start sc s xs) (b : BeforeReturn other rc t xs) :
    releaseEvents s = releaseEvents t := by
  have pc : s.pc = t.pc := by rw [a.pos,b.pos,same.pc]
  have sp : s.reg 2 = t.reg 2 := by rw [a.active.top,b.active.top,same.stack]
  exact congrArg nativeEvents (BlsMillerLoop.RISCV64.release_public pc sp)

#print axioms BeforeReturn.outcome
#print axioms BeforeReturn.restore
#print axioms BeforeReturn.releasePath
#print axioms BeforeReturn.public

end Crypto.BlsPairingCheck.RISCV64
