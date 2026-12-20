import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceEntry

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Crypto.Kzg.BatchImages.RISCV64 (startCode ops reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchImages.RISCV64 (stackMemory)
open Crypto.Poly1305.RISCV64 (savedOffset reservedStack savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

structure Restoration (s u : CPU) : Prop where
  stack : u.reg 2 = s.reg 2
  pc : u.pc = s.reg 1 &&& ~~~(1#64)
  mem : u.mem = stackMemory s
  regs : ∀ j : Fin 13, u.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register

theorem savedLink (s : CPU) :
    (stackMemory s).read64 (s.reg 2 - 112#64) = s.reg 1 := by
  have w := writeWords_word s.mem (savedBase s) (fun i => s.reg (frameSlot i).register)
    13 0 (by decide) (by decide)
  simp only [Nat.mul_zero,BitVec.add_zero] at w
  exact w

theorem Save.restore {ctx : Context} {s u : CPU} (h : Save ctx s)
    (ret : Restored (cpu .save s) u) : Restoration s u := by
  obtain ⟨short,i,done,args,ram⟩ := ret
  have arg := args.trans h.preserves.args
  have mem := ram.trans h.preserves.mem
  have sp : i.reg 2 = s.reg 2 - 160#64 := congrArg Snapshot.stack arg
  have base : i.reg 2 + 48#64 = s.reg 2 - 112#64 := by
    rw [sp]
    exact (show ∀ a : BitVec 64, a - 160#64 + 48#64 = a - 112#64 from fun a => by bv_omega) _
  refine ⟨?_,?_,done.mem.trans mem,?_⟩
  · rw [done.stack,sp,BitVec.sub_add_cancel]
  · rw [done.pc,base,mem,savedLink]
  · intro j
    have eq := done.saved _ (frameSlot_mem j)
    rw [savedOffset,frameSlot_index,BitVec.ofNat_add,← BitVec.add_assoc,mem] at eq
    have first : i.reg 2 + BitVec.ofNat 64 48 = s.reg 2 - 112#64 := base
    rw [first] at eq
    refine eq.trans ?_
    unfold stackMemory
    exact writeWords_word _ _ _ 13 j.val j.isLt (by decide)

#print axioms savedLink
#print axioms Save.restore
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
