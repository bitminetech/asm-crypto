import Proofs.SHA512OneShot.ARM64FinalizeBlocks
import Proofs.SHA512OneShot.ARM64FinalizeDigest

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word Block State compress)
open Crypto.Reference.SHA512Digest (stateWords_injective)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.SHA512Block.ARM64 (seedCall_effect hashAddress inputHash)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def finalPrepared (s : Arm64.State) (length : Word) :=
  prepareLength (padBlock s (length.toNat % 128)) (length.toNat % 128)

def finalBody (s : Arm64.State) (length : Word) := finalDigest (finalPrepared s length)

structure FinalBodyInput (s : Arm64.State) (length : Word) (first last : Block) : Prop where
  padding : PadInput s length
  optional : PrepareLengthInput (padBlock s (length.toNat % 128)) length first
  lastBlock : FinalDigestInput (finalPrepared s length) length last

def finalCompression (length : Word) (first last : Block) (state : State) : State :=
  compress last (if length.toNat % 128 < 112 then state else compress first state)

structure FinalBodyResult (s out : Arm64.State) (length : Word) (first last : Block) : Prop where
  cursor : out.pc = s.pc + 156#64
  stack : out.sp = s.sp
  digest : ∀ i : Fin 64,
    out.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 i.val) = (finalCompression length first last (updateHash s)).bytes[i.val].toBitVec

private theorem contextBefore (base : Word) (i j : Fin 8) (start : Nat) (which : start = 72 ∨ start = 184 ∨ start = 192) :
    128 ≤ (base + wordOffset i.val + BitVec.ofNat 64 j.val - (base + BitVec.ofNat 64 start)).toNat := by
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel]
  rcases which with rfl | rfl | rfl
  · exact (show ∀ i j : Fin 8, 128 ≤ (wordOffset i.val + BitVec.ofNat 64 j.val - 72#64).toNat
      by decide +kernel) i j
  · exact (show ∀ i j : Fin 8, 128 ≤ (wordOffset i.val + BitVec.ofNat 64 j.val - 184#64).toNat
      by decide +kernel) i j
  · exact (show ∀ i j : Fin 8, 128 ≤ (wordOffset i.val + BitVec.ofNat 64 j.val - 192#64).toNat
      by decide +kernel) i j

private theorem pad_keeps_hash (s : Arm64.State) (length : Word) (ready : PadInput s length)
    (layout : s.readReg64 .x21 = s.readReg64 .x19 + 72#64) : updateHash (padBlock s (length.toNat % 128)) = updateHash s := by
  let padded := padBlock s (length.toNat % 128)
  have begun := padBlock_result s length ready
  apply stateWords_injective
  apply Vector.ext
  intro i h
  let j : Fin 8 := ⟨i, h⟩
  change (updateHash padded).words.get j = (updateHash s).words.get j
  rw [updateHash_at, updateHash_at, show padded.readReg64 .x19 = _ from begun.context]
  apply read64_eq_of_cells
  intro k
  apply begun.outside
  rw [layout]
  exact contextBefore _ j k 72 (.inl rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem afterLength_hash (staging : Arm64.State) (length : Word)
    (grant : LengthGrants staging length) (buffer : staging.readReg64 .x21 = staging.readReg64 .x19 + 72#64) :
    inputHash (enterLastBlock staging) = updateHash staging := by
  let entered := enterLastBlock staging
  have lengthEffect := length_effect staging length grant
  have linked := seedCall_effect (writeLength staging)
  have address : hashAddress entered = staging.readReg64 .x19 := linked.context.trans lengthEffect.context
  have contents : entered.mem = (staging.mem.write64 (staging.readReg64 .x21 + 112#64) (Arm64.rev64 (length >>> 61))).write64
      (staging.readReg64 .x21 + 120#64) (Arm64.rev64 (length <<< 3)) := linked.memory.trans lengthEffect.memory
  apply stateWords_injective
  apply Vector.ext
  intro i h
  let j : Fin 8 := ⟨i, h⟩
  change (inputHash entered).words.get j = (updateHash staging).words.get j
  have atWord (u : Arm64.State) : (inputHash u).words.get j = u.mem.read64 (hashAddress u + wordOffset j.val) := by
    exact (show ∀ k : Fin 8, (inputHash u).words.get k = u.mem.read64 (hashAddress u + wordOffset k.val) by
      intro k; fin_cases k <;> rfl) j
  rw [atWord, updateHash_at, address, contents]
  apply read64_eq_of_cells
  intro k
  let p := staging.readReg64 .x19 + wordOffset j.val + BitVec.ofNat 64 k.val
  have high : 8 ≤ (p - (staging.readReg64 .x21 + 112#64)).toNat := by
    rw [buffer, BitVec.add_assoc]
    exact (by decide : 8 ≤ 128).trans (contextBefore _ j k 184 (.inr (.inl rfl)))
  have low : 8 ≤ (p - (staging.readReg64 .x21 + 120#64)).toNat := by
    rw [buffer, BitVec.add_assoc]
    exact (by decide : 8 ≤ 128).trans (contextBefore _ j k 192 (.inr (.inr rfl)))
  rw [write64_cells_outside _ _ _ _ low, write64_cells_outside _ _ _ _ high]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem finalBody_result (s : Arm64.State) (length : Word) (first last : Block)
    (ready : FinalBodyInput s length first last) : FinalBodyResult s (finalBody s length) length first last := by
  let pad := padBlock s (length.toNat % 128)
  let staging := finalPrepared s length
  let entered := enterLastBlock staging
  have marked := padBlock_result s length ready.padding
  have sized := prepareLength_result pad length first ready.optional
  have digest := finalDigest_result staging length last ready.lastBlock
  have stack : staging.sp = s.sp := sized.stack.trans marked.stack
  have layout : s.readReg64 .x21 = s.readReg64 .x19 + 72#64 :=
    marked.buffer.symm.trans (ready.optional.layout.trans (congrArg (· + 72#64) marked.context))
  have buffer : staging.readReg64 .x21 = staging.readReg64 .x19 + 72#64 :=
    sized.buffer.trans (ready.optional.layout.trans (congrArg (· + 72#64) sized.context.symm))
  have before : inputHash entered = updateHash staging := afterLength_hash staging length ready.lastBlock.grants buffer
  have firstHash := prepareLength_hash pad length first ready.optional
  have preserved := pad_keeps_hash s length ready.padding layout
  have ending : compress last (inputHash entered) = finalCompression length first last (updateHash s) := by
    rw [before, show updateHash staging = _ from firstHash, preserved, finalCompression]
  refine ⟨?_, digest.stack.trans stack, ?_⟩
  · change (finalDigest staging).pc = _
    rw [digest.cursor, show staging.pc = _ from sized.cursor, show pad.pc = _ from marked.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro i
    have words := digest.digest i
    have target : staging.readReg64 .x20 = s.readReg64 .x20 := sized.output.trans marked.output
    rw [target, ending] at words
    exact words

end Crypto.SHA512OneShot.ARM64
