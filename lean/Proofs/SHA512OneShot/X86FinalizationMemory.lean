import Proofs.SHA512OneShot.X86FinalizeDigest

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.X86_64 (byteView_read64 byteView_write64)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.SHA512Block.X86_64 (inputHash hashAddress digestAddress finalLengthDone finalLengthReady finalLengthStore_effect)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Digest (stateWords_injective)

theorem clearMemory_outside (m : Mem) (base p : Val) (n : Nat)
    (outside : ∀ i < n, 8 ≤ (p - (base + BitVec.ofNat 64 (8 * i))).toNat) :
    (clearMemory m base n).read p = m.read p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clearMemory, store64_outside _ _ _ _ (outside n (by omega))]
    exact ih (fun i hi => outside i (by omega))

private theorem hashWords (s : Cpu) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.readSize .q (hashAddress s + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

/-- The length stores and the real call's return-address push leave the input chaining words untouched. -/
theorem lastEntry_hash (s : Cpu) (count : Val) (last : Block) (ready : FinalDigestInput s count last)
    (separate : ∀ i j : Fin 8,
      let p := digestAddress s i.val + BitVec.ofNat 64 j.val
      8 ≤ (p - (s.regs.get .r12 + 112#64)).toNat ∧
      8 ≤ (p - (s.regs.get .r12 + 120#64)).toNat ∧
      8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat) :
    ∀ i : Fin 8, (inputHash (lastEntry s)).words.get i = s.mem.readSize .q (digestAddress s i.val) := by
  let write := finalLengthDone s
  let entered := lastEntry s
  have readyLen := lengthRead_effect s ready.live count ready.length
  have stored := finalLengthStore_effect (finalLengthReady s) readyLen.live
  have atPC : write.rip = s.rip + 31#64 := by
    rw [show write.rip = _ from stored.pc, readyLen.pc, BitVec.add_assoc]
    rfl
  have launch := finalCall_effect write 116#64 stored.live (by
    rw [atPC, BitVec.add_assoc, BitVec.add_assoc]
    exact ready.linked)
  have selected : hashAddress entered = s.regs.get .rbx :=
    launch.hash.trans (length_keepsReg s ready.live count ready.length .rbx (by decide) (by decide))
  have stack : write.regs.get .rsp = s.regs.get .rsp :=
    length_keepsReg s ready.live count ready.length .rsp (by decide) (by decide)
  have stores := length_memory s ready.live count ready.length
  intro i
  rw [hashWords, show hashAddress entered = _ from selected, ← digestAddress,
    show entered.mem = _ from launch.memory, stack, show write.mem = _ from stores,
    byteView_read64, byteView_read64, byteView_write64, byteView_write64, byteView_write64]
  apply read64_eq_of_cells
  intro j
  have extents := separate i j
  rw [write64_cells_outside _ _ _ _ extents.2.2, write64_cells_outside _ _ _ _ extents.2.1,
    write64_cells_outside _ _ _ _ extents.1]

end Crypto.SHA512OneShot.X86_64
