import Proofs.BlsFpPow.RISCVStandardActiveCall
import Proofs.BlsFpPow.RISCVStandardCopyBack

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpPow.RISCV64 (execute runCopy)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem multiply_accumulator {base : Addr} (c : Invocation base) {s : CPU} (power : Nat) (i : Fin 16)
    (positive : 0 < i.val) (current : ActiveAccumulator c s 0 power) (digit : s.reg 21#5 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + 340#64) (images : Images base s) :
    ∃ out events, events.length = Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 46 ∧
      Native base s events out ∧ ActiveAccumulator c out 0 (power + i.val) ∧
      out.pc = base + 390#64 ∧ out.reg 19#5 = s.reg 19#5 := by
  let prepared := execute multiplyArgs s
  have moving := multiply_pointers s i digit
  have atEdge : prepared.pc = callAddress base 5 := by rw [moving.pc, pc, BitVec.add_assoc]; rfl
  have src : s.reg 2#5 = (slot c.cpu 0).base := by rw [current.frame.work.stack, slot_address]; simp
  have dest : s.reg 2#5 + 48#64 = (slot c.cpu 1).base := by rw [current.frame.work.stack, slot_address]; rfl
  have other : tableAddress s i.val = (slot c.cpu (digitSlot i)).base := by
    rw [tableAddress, current.frame.work.stack, slot_address]; rfl
  have different : (1 : Slot) ≠ digitSlot i := by
    intro h
    have e := congrArg Fin.val h
    simp [digitSlot] at e
    omega
  have path := multiply_args_path c pc images
  obtain ⟨product, after, ret, keep⟩ := active_call c current 5 moving dest src other (by decide) (by decide) different
    (current.entries i positive) path atEdge images
  have backPC : (childOutput base 5 prepared).pc = base + 364#64 := by
    rw [ret, returnAddress, callAddress, BitVec.add_assoc]; rfl
  let middle := childOutput base 5 prepared
  let first := execute copyBackArgs middle
  let out := runCopy first 6
  obtain ⟨copy, result, finish, index⟩ := copy_back_exact c after backPC (product.keep_images images)
  refine ⟨out, _, ?_, product.append (Native.ofWrapper copy), result, finish, index.trans keep⟩
  rw [List.length_append, List.length_append, product_count]
  have setupCount : (observations multiplyArgs s).length = 6 := rfl
  have backCount : (observations copyBackArgs middle).length = 3 := rfl
  have copyCount : (repeatedCopyEvents first.pc (source first) (target first) 6).length = 36 := rfl
  rw [setupCount, List.length_append, backCount, copyCount]
  omega

end Crypto.BlsFpPow.RISCV64.Standard
