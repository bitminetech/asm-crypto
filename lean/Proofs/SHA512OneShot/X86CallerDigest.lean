import Proofs.SHA512OneShot.X86CallerLastBlock
import Proofs.SHA512OneShot.X86CallerChaining

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (compress initial)
open Crypto.Reference.SHA512Digest (messageBlocks firstPadBlock lastPadBlock sha512 hash_after_padding stateWords_injective)
open Crypto.SHA512Block.X86_64 (digestAddress inputHash hashAddress)

theorem callerFinalBodyInput {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    FinalBodyInput (callerFinalizeSaved s m) (BitVec.ofNat 64 m.bytes.size)
      (firstPadBlock m.bytes.data) (lastPadBlock m.bytes.data) := by
  have placement := callerPreparedLength_site call
  have tail : (BitVec.ofNat 64 m.bytes.size).toNat % 128 = m.bytes.size % 128 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.memory.countFits]
  refine ⟨callerPadInput call, ?_, callerFinalDigestInput call, ?_⟩
  · rw [tail]
    exact callerOptionalBlock call
  · intro i j
    change 8 ≤ (digestAddress (callerPreparedLength s m) i.val + BitVec.ofNat 64 j.val -
      ((callerPreparedLength s m).regs.get .r12 + 112#64)).toNat ∧
      8 ≤ (digestAddress (callerPreparedLength s m) i.val + BitVec.ofNat 64 j.val -
        ((callerPreparedLength s m).regs.get .r12 + 120#64)).toNat ∧
      8 ≤ (digestAddress (callerPreparedLength s m) i.val + BitVec.ofNat 64 j.val -
        ((callerPreparedLength s m).regs.get .rsp - 8#64)).toNat
    rw [digestAddress, placement.context, placement.buffer, placement.stack, BitVec.sub_sub]
    let ctx := s.regs.get .rsp - 264#64
    have gap (l : Val) :
        ctx + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (ctx + (72#64 + l)) =
          BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (72#64 + l) := by
      rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm ctx, BitVec.add_sub_cancel]
    rw [BitVec.add_assoc ctx 72#64, BitVec.add_assoc ctx 72#64, gap, gap]
    rw [show 328#64 + 8#64 = 336#64 from rfl, BitVec.add_assoc, moveBase]
    exact (show ∀ i j : Fin 8,
      8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (72#64 + 112#64)).toNat ∧
      8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (72#64 + 120#64)).toNat ∧
      8 ≤ (336#64 - 264#64 + (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)).toNat by decide +kernel) i j

def callerDigestDone (s : Cpu) (m : ByteList) := finalBody (callerFinalizeSaved s m) (BitVec.ofNat 64 m.bytes.size)

set_option maxRecDepth 8192 in
theorem callerDigest_bytes {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (i : Fin 64) :
    (callerDigestDone s m).mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (sha512 m).2[i.val].toBitVec := by
  let start := callerFinalizeSaved s m
  let blocks := messageBlocks m.bytes.data
  let count := BitVec.ofNat 64 m.bytes.size
  let ctx := s.regs.get .rsp - 264#64
  let up := callerUpdateBody s m
  let f := callerBlockFront s
  have prepared := callerFinalizeSite call
  have front := callerUpdateFront call
  have update := updateBody_result f blocks (callerUpdateData call)
  have core := finalBody_result start count (firstPadBlock m.bytes.data) (lastPadBlock m.bytes.data) (callerFinalBodyInput call)
  have digest := core.digest i
  have word (j : Fin 8) :
      (inputHash start).words.get j = start.mem.readSize .q (ctx + BitVec.ofNat 64 (8 * j.val)) := by
    have same (t : Cpu) (k : Fin 8) :
        (inputHash t).words.get k = t.mem.readSize .q (hashAddress t + BitVec.ofNat 64 (8 * k.val)) := by
      fin_cases k <;> rfl
    rw [same, show hashAddress start = ctx from prepared.context]
  have chaining : inputHash start = readContext up ctx := by
    apply stateWords_injective
    apply Vector.ext
    intro k hk
    let j : Fin 8 := ⟨k, hk⟩
    change (inputHash start).words.get j = (readContext up ctx).words.get j
    rw [word j, readContext_word, Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_read64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro o
    have exactByte := finalSave_contextByte call (8 * j.val + o.val) (by have := j.isLt; have := o.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at exactByte
    exact congrArg (fun b => some (none, b)) exactByte
  have after : readContext up ctx = blocks.foldl (fun h b => compress b h) initial := by
    have words := update.digest
    rw [show f.regs.get .rbx = ctx from front.context, frontInitialHash call] at words
    exact words
  have toNat : count.toNat = m.bytes.size := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt call.memory.countFits)
  have ref := hash_after_padding m.bytes.data (blocks.foldl (fun h b => compress b h) initial) rfl
  rw [show start.regs.get .rsi = _ from prepared.output, chaining, after, finalCompression, toNat] at digest
  rw [show (sha512 m).2 = _ from ref]
  exact digest

end Crypto.SHA512OneShot.X86_64
