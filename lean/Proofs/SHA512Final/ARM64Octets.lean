import Proofs.SHA512Final.ARM64Frame
import Proofs.SHA512Final.ReferencePadding
import Proofs.SHA512OneShot.PaddingOctets

namespace Crypto.SHA512Final.ARM64

open Crypto.ARM64.Imported (read8_of_cell runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot (blockFromBytes firstPad_fromOctets lastPad_fromOctets encodedLengthMemory
  encodedLength_outside encodedLength_bytes)
open Crypto.SHA512OneShot.ARM64 (clearIndex clearPrefix_effect length_effect)

set_option maxRecDepth 8192 in
theorem extra_octets {base s input} (entry : BorrowEntry base s input) (source : TailLoaded s input)
    (long : 112 ≤ input.count.toNat % 128) :
    let state := extraEntry (selected s input)
    blockFromBytes state.mem (state.readReg64 .x1) = firstPadBlock (paddingWitness input) := by
  let state := extraEntry (selected s input)
  have prior := padding_replays entry.toOpeningEntry source
  have position := prior.pc.trans (congrArg ((base + 464#64) + ·) (if_neg (Nat.not_lt_of_ge long)))
  have effect := extraEntry_effect (selected s input) position
  change blockFromBytes state.mem (state.readReg64 .x1) = firstPadBlock (paddingWitness input)
  rw [show state.mem = _ from effect.memory,
    show state.readReg64 .x1 = _ from effect.data, prior.buffer]
  apply firstPad_fromOctets
  · simpa only [paddingWitness_size] using long
  · intro j fit
    have bound : j < input.count.toNat % 128 := by simpa only [paddingWitness_size] using fit
    exact ((congrArg UInt8.ofBitVec (prior.tail ⟨j, bound⟩)).trans
      (UInt8.ofBitVec_toBitVec _)).trans (paddingWitness_tail input j bound).symm
  · rw [paddingWitness_size]
    exact prior.marker
  · intro j after fit
    exact prior.zeros j (by simpa only [paddingWitness_size] using after) fit

private theorem clearedPrefixByte (mem : Arm64.Memory) (p : Word) (j : Nat) (fit : j < 112) :
    (writeWords mem p (fun _ => 0#64) 14).read8 (p + BitVec.ofNat 64 j) = 0#8 := by
  let i := j / 8
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have num : 8 * i + k.val = j := by dsimp [i, k]; omega
  have loc : p + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, num]
  rw [loc, writeWords_byte _ _ _ 14 i k (by dsimp [i]; omega) (by decide)]
  exact (show ∀ k : Fin 8, (0#64).extractLsb' (8 * k.val) 8 = 0#8 by decide +kernel) k

set_option maxRecDepth 8192 in
private theorem lengthZeros {base s input} (entry : BorrowEntry base s input) (source : TailLoaded s input)
    (long : 112 ≤ input.count.toNat % 128) (j : Nat) (fit : j < 112) :
    let t := beforeLength s input.count
    t.mem.read8 (t.readReg64 .x21 + BitVec.ofNat 64 j) = 0#8 := by
  let old := afterExtra s input
  let indexed := runDecoded clearIndex old
  let t := beforeLength s input.count
  have same : t = clearExtraBuffer old := if_neg (Nat.not_lt_of_ge long)
  have grants := (before_length_replays entry source).2 long
  have effect := clearPrefix_effect indexed (indexEffects old).2.1 (clearReady old grants) 14 (by decide)
  have mem : (clearExtraBuffer old).mem = _ := effect.memory
  have buf : (clearExtraBuffer old).readReg64 .x21 = _ := effect.buffer
  change t.mem.read8 (t.readReg64 .x21 + BitVec.ofNat 64 j) = 0#8
  rw [same, mem, buf]
  exact clearedPrefixByte _ _ j fit

set_option maxRecDepth 8192 in
theorem last_memory {base s input} (entry : BorrowEntry base s input) (source : TailLoaded s input) :
    let t := beforeLength s input.count
    (lastEntry s input).mem = encodedLengthMemory t.mem (t.readReg64 .x21 + 112#64) input.count := by
  let t := beforeLength s input.count
  let next := lastEntry s input
  let padded := paddedFinal s input.count
  have grants := preparation_grants entry source
  obtain ⟨_, pc, _, _⟩ := finalPreparation_replays s grants entry.pc entry.text entry.live
  have effect := shortEntry_effect padded pc
  have length := length_effect t input.count grants.encode
  change next.mem = encodedLengthMemory t.mem (t.readReg64 .x21 + 112#64) input.count
  have step : next.mem = padded.mem := effect.memory
  have stored : padded.mem = _ := length.memory
  rw [step, stored]
  unfold encodedLengthMemory
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem last_octets {base s input} (entry : BorrowEntry base s input) (source : TailLoaded s input) :
    let next := lastEntry s input
    blockFromBytes next.mem (next.readReg64 .x1) = lastPadBlock (paddingWitness input) := by
  let t := beforeLength s input.count
  let next := lastEntry s input
  let padded := paddedFinal s input.count
  let p := t.readReg64 .x21
  have grants := preparation_grants entry source
  obtain ⟨_, pc, _, _⟩ := finalPreparation_replays s grants entry.pc entry.text entry.live
  have effect := shortEntry_effect padded pc
  have length := length_effect t input.count grants.encode
  have buffer : next.readReg64 .x1 = p := effect.data.trans length.buffer
  have memory : next.mem = encodedLengthMemory t.mem (p + 112#64) input.count := last_memory entry source
  have keep (j : Nat) (fit : j < 112) :
      next.mem.read8 (p + BitVec.ofNat 64 j) = t.mem.read8 (p + BitVec.ofNat 64 j) := by
    apply read8_of_cell
    rw [memory]
    apply encodedLength_outside
    rw [← BitVec.sub_sub, BitVec.add_comm p, BitVec.add_sub_cancel]
    exact (show ∀ k : Fin 112, 16 ≤ (BitVec.ofNat 64 k.val - 112#64).toNat by decide +kernel) ⟨j, fit⟩
  change blockFromBytes next.mem (next.readReg64 .x1) = lastPadBlock (paddingWitness input)
  rw [buffer]
  apply lastPad_fromOctets
  · intro shortWitness
    have short : input.count.toNat % 128 < 112 := by simpa only [paddingWitness_size] using shortWitness
    have same : t = selected s input := if_pos short
    have prior := padding_replays entry.toOpeningEntry source
    have preserve (j : Nat) (fit : j < 112) :
        next.mem.read8 (p + BitVec.ofNat 64 j) =
          (selected s input).mem.read8 (s.readReg64 .x0 + 72#64 + BitVec.ofNat 64 j) :=
      (keep j fit).trans ((congrArg (fun st : Arm64.State => st.mem.read8 (st.readReg64 .x21 + BitVec.ofNat 64 j)) same).trans
        (congrArg (fun q : Word => (selected s input).mem.read8 (q + BitVec.ofNat 64 j)) prior.buffer))
    refine ⟨?_, ?_, ?_⟩
    · intro j fit
      have bound : j < input.count.toNat % 128 := by simpa only [paddingWitness_size] using fit
      exact ((congrArg UInt8.ofBitVec ((preserve j (bound.trans short)).trans (prior.tail ⟨j, bound⟩))).trans
        (UInt8.ofBitVec_toBitVec _)).trans (paddingWitness_tail input j bound).symm
    · rw [paddingWitness_size]
      exact (preserve _ short).trans prior.marker
    · intro j after fit
      exact (preserve j fit).trans (prior.zeros j (by simpa only [paddingWitness_size] using after) (fit.trans (by decide)))
  · intro long j fit
    exact (keep j fit).trans (lengthZeros entry source (by simpa only [paddingWitness_size] using long) j fit)
  · intro i
    rw [memory, BitVec.ofNat_add, ← BitVec.add_assoc]
    have byte := encodedLength_bytes t.mem (p + 112#64) input.count i
    rw [paddingWitness_size]
    exact (congrArg UInt8.ofBitVec byte).trans (UInt8.ofBitVec_toBitVec _)

end Crypto.SHA512Final.ARM64
