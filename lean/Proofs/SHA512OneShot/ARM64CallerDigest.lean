import Proofs.SHA512OneShot.ARM64CallerLastBlock

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word compress initial)
open Crypto.Reference.SHA512Digest (messageBlocks firstPadBlock lastPadBlock hash_after_padding sha512 stateWords_injective)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta)

abbrev Invocation.digestDone {base : Word} (call : Invocation base) :=
  finalBody (callerFinalizeStarted call.view call.message) (BitVec.ofNat 64 call.message.bytes.size)

private theorem updateHashWord (s : Arm64.State) (i : Fin 8) :
    (updateHash s).words.get i = s.mem.read64 (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

set_option maxRecDepth 8192 in
theorem callerDigest_bytes {base : Word} (call : Invocation base) (i : Fin 64) :
    call.digestDone.mem.read8 (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) = (sha512 call.message).2[i.val].toBitVec := by
  let s := call.view
  let m := call.message
  let out := callerFinalizeStarted s m
  let f := call.blockFront
  let up := callerUpdateBody s m
  let blocks := messageBlocks m.bytes.data
  let count := BitVec.ofNat 64 m.bytes.size
  let ctx := s.sp - 304#64
  have initial := callerBlockSite call
  have site := callerFinalizeSite call
  have update := updateBody_result f blocks (callerUpdateData call)
  have final := finalBody_result out count (firstPadBlock m.bytes.data) (lastPadBlock m.bytes.data)
    ⟨callerPadInput call, callerPrepareLength call, callerDigestInput call⟩
  have chained : updateHash out = updateHash up := by
    apply stateWords_injective
    apply Vector.ext
    intro j hj
    let k : Fin 8 := ⟨j, hj⟩
    change (updateHash out).words.get k = (updateHash up).words.get k
    rw [updateHashWord, updateHashWord, show out.readReg64 .x19 = ctx from site.context,
      show up.readReg64 .x19 = _ from update.context, show f.readReg64 .x19 = ctx from initial.context]
    apply read64_eq_of_cells
    intro q
    apply finalStarted_keepsCell call
    rw [site.entryStack, BitVec.sub_sub, show 304#64 + 96#64 = 400#64 from rfl]
    have position : ctx + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 q.val =
        s.sp - 400#64 + BitVec.ofNat 64 (96 + (8 * k.val + q.val)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.ofNat_add 96, ← BitVec.add_assoc]
      congr 1
      unfold ctx
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [position, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := k.isLt; have := q.isLt; omega)]
    omega
  have data := final.digest i
  have folded : updateHash up = blocks.foldl (fun h b => compress b h) Crypto.Reference.SHA512Block.initial := by
    have fromUpdate := update.digest
    rw [show updateHash f = _ from initial.digest] at fromUpdate
    exact fromUpdate
  have length : count.toNat = m.bytes.size := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt call.caller.memory.countFits)
  have reference := hash_after_padding m.bytes.data
    (blocks.foldl (fun h b => compress b h) Crypto.Reference.SHA512Block.initial) rfl
  rw [show out.readReg64 .x20 = _ from site.destination, chained, folded, finalCompression, length] at data
  rw [show (sha512 m).2 = _ from reference]
  exact data

end Crypto.SHA512OneShot.ARM64
