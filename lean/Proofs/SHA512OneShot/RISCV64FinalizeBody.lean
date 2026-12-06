import Proofs.SHA512OneShot.RISCV64FinalizeHash

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.SHA512Block.RISCV64 (seedBuffer DigestDisjoint wordOffset outsideFrame)
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Digest (stateWords_injective)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def finalLengthEntry (s : CPU) (n : Nat) :=
  prepFinalLength (padBlock s n) n

def finalBody (s : CPU) (n : Nat) := finishDigest (finalLengthEntry s n)

def finalHash (n : Nat) (initial : State) (first last : Block) :=
  compress last (if n < 112 then initial else compress first initial)

structure FinalBodyInput (s : CPU) (count : BitVec 64) (first last : Block) : Prop where
  stored : s.mem.read64 (s.reg 10#5 + 64#64) = count
  paddedCount : (padBlock s (count.toNat % 128)).mem.read64
    ((padBlock s (count.toNat % 128)).reg 8#5 + 64#64) = count
  extra : 112 ≤ count.toNat % 128 → CompressorInput (padExtraEntry (padBlock s (count.toNat % 128))) [first]
  lastCount : (finalLengthEntry s (count.toNat % 128)).mem.read64
    ((finalLengthEntry s (count.toNat % 128)).reg 8#5 + 64#64) = count
  final : CompressorInput (digestCall (finalLengthEntry s (count.toNat % 128))) [last]
  digestSeparate : DigestDisjoint (digestStart (finalLengthEntry s (count.toNat % 128)))

structure FinalBodyResult (s out : CPU) (n : Nat) (first last : Block) : Prop where
  cursor : out.pc = s.pc + 248#64
  stack : out.reg 2#5 = s.reg 2#5
  digest : ∀ i : Fin 64, out.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) =
    (finalHash n (contextHash s (s.reg 10#5)) first last).bytes[i.val].toBitVec

private theorem beforePaddedBuffer (base : BitVec 64) (i j : Fin 8) :
    128 ≤ (base + wordOffset i.val + BitVec.ofNat 64 j.val - (base + 72#64)).toNat := by
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel]
  exact (show ∀ i j : Fin 8, 128 ≤ (wordOffset i.val + BitVec.ofNat 64 j.val - 72#64).toNat by
    decide +kernel) i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem finalBody_result (s : CPU) (count : BitVec 64) (first last : Block)
    (input : FinalBodyInput s count first last) :
    FinalBodyResult s (finalBody s (count.toNat % 128)) (count.toNat % 128) first last := by
  let n := count.toNat % 128
  let padded := padBlock s n
  let prepared := finalLengthEntry s n
  have pad := padBlock_effect s count input.stored
  have route := prepFinalLength_effect padded count input.paddedCount first input.extra
  have nearby : padded.reg 18#5 = padded.reg 8#5 + 72#64 :=
    pad.buffer.trans ((congrArg (· + 72#64) pad.context).symm)
  have buffer : prepared.reg 18#5 = prepared.reg 8#5 + 72#64 :=
    route.buffer.trans (nearby.trans ((congrArg (· + 72#64) route.context).symm))
  have carries := finishDigest_result prepared count last input.lastCount input.final input.digestSeparate
  have previous : contextHash padded (padded.reg 8#5) = contextHash s (s.reg 10#5) := by
    apply stateWords_injective
    apply Vector.ext
    intro k valid
    let i : Fin 8 := ⟨k, valid⟩
    change (contextHash padded (padded.reg 8#5)).words.get i = (contextHash s (s.reg 10#5)).words.get i
    rw [contextHash_word, contextHash_word, show padded.reg 8#5 = _ from pad.context]
    apply read64_eq_of_cells
    intro j
    exact pad.outside _ (beforePaddedBuffer (s.reg 10#5) i j)
  have h : contextHash prepared (prepared.reg 8#5) =
      if n < 112 then contextHash s (s.reg 10#5) else compress first (contextHash s (s.reg 10#5)) := by
    apply stateWords_injective
    apply Vector.ext
    intro k valid
    let i : Fin 8 := ⟨k, valid⟩
    change (contextHash prepared (prepared.reg 8#5)).words.get i = _
    rw [contextHash_word, show prepared.reg 8#5 = _ from route.context]
    have fold := prepFinalLength_hash padded count input.paddedCount nearby first input.extra i
    rwa [previous] at fold
  have finalInput : Crypto.SHA512Block.RISCV64.inputHash (digestCall prepared) = _ :=
    (digestCall_hash prepared count input.lastCount buffer).trans h
  have dst : prepared.reg 9#5 = s.reg 11#5 := route.output.trans pad.output
  refine ⟨?_, carries.stack.trans (route.stack.trans pad.stack), ?_⟩
  · have pc : (finalBody s n).pc = prepared.pc + 152#64 := carries.cursor
    rw [pc, show prepared.pc = _ from route.cursor, show padded.pc = _ from pad.cursor]
    simp [BitVec.add_assoc]
  · intro i
    have bytes := carries.digest i
    rw [dst, finalInput] at bytes
    exact bytes

theorem finalBody_eq (s : CPU) (n : Nat) : finalBody s n = finishDigest (finalLengthEntry s n) := rfl

attribute [local irreducible] finishDigest

set_option maxRecDepth 8192 in
theorem finalBody_outside (s : CPU) (count : BitVec 64) (first last : Block)
    (input : FinalBodyInput s count first last) (p : Addr)
    (firstFrame : 112 ≤ count.toNat % 128 → outsideFrame (padExtraEntry (padBlock s (count.toNat % 128))) p)
    (lastFrame : outsideFrame (digestCall (finalLengthEntry s (count.toNat % 128))) p)
    (buffer : 128 ≤ (p - seedBuffer s).toNat) (hash : 64 ≤ (p - s.reg 10#5).toNat)
    (output : 64 ≤ (p - s.reg 11#5).toNat) :
    (finalBody s (count.toNat % 128)).mem.cells p = s.mem.cells p := by
  let n := count.toNat % 128
  let padded := padBlock s n
  let prepared := finalLengthEntry s n
  have pad := padBlock_effect s count input.stored
  have route := prepFinalLength_effect padded count input.paddedCount first input.extra
  have dest : prepared.reg 9#5 = s.reg 11#5 := route.output.trans pad.output
  have ctx : prepared.reg 8#5 = s.reg 10#5 := route.context.trans pad.context
  have localBuf : prepared.reg 18#5 = seedBuffer s := route.buffer.trans pad.buffer
  have lengthAway : 16 ≤ (p - (prepared.reg 18#5 + 112#64)).toNat := by
    rw [localBuf, ← BitVec.sub_sub]
    have enough : (112#64 : Addr) ≤ p - seedBuffer s := by
      rw [BitVec.le_def]
      exact (by decide : 112 ≤ 128).trans buffer
    rw [BitVec.toNat_sub_of_le enough]
    change 16 ≤ (p - seedBuffer s).toNat - 112
    omega
  have digestAway : 64 ≤ (p - prepared.reg 8#5).toNat :=
    (congrArg (fun a : Addr => 64 ≤ (p - a).toNat) ctx).mpr hash
  have outputAway : 64 ≤ (p - prepared.reg 9#5).toNat :=
    (congrArg (fun a : Addr => 64 ≤ (p - a).toNat) dest).mpr output
  have stageAway : 112 ≤ (p - padded.reg 18#5).toNat :=
    (congrArg (fun a : Addr => 112 ≤ (p - a).toNat) pad.buffer).mpr
      ((by decide : 112 ≤ 128).trans buffer)
  have hashAway : 64 ≤ (p - padded.reg 8#5).toNat :=
    (congrArg (fun a : Addr => 64 ≤ (p - a).toNat) pad.context).mpr hash
  have before : prepared.mem.cells p = padded.mem.cells p :=
    prepFinalLength_outside padded count input.paddedCount first input.extra p firstFrame hashAway stageAway
  have bytes : (finishDigest prepared).mem.cells p = prepared.mem.cells p :=
    finishDigest_outside prepared count last input.lastCount input.final input.digestSeparate p
      lastFrame lengthAway digestAway outputAway
  have framed : padded.mem.cells p = s.mem.cells p := pad.outside p buffer
  rw [finalBody_eq]
  exact (bytes.trans before).trans framed

end Crypto.SHA512OneShot.RISCV64
