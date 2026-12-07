import Proofs.SHA512Blocks.RISCV64Subcall
import Proofs.SHA512Blocks.MessageBlocks

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.ChaCha20 (readBytes)
open Crypto.Reference.SHA512Block (Word compress initial)
open Crypto.Reference.SHA512Blocks (readBlocks readState sha512Blocks compressBlocks)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.SHA512Block.RISCV64 (wordOffset)

set_option maxRecDepth 8192 in
theorem Subcall.messagePrefix {s : CPU} {count : Word} (subcall : Subcall s count) (message : Array UInt8)
    (extent : count.toNat = message.size / 128)
    (bytes : ∀ j : Fin (128 * count.toNat), s.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 j.val) =
      message[j.val]!.toBitVec)
    (iv : readState (snapshot s count).state = initial) (i : Fin 8) :
    (returned s count.toNat).mem.read64 (s.reg 10#5 + wordOffset i.val) =
      ((messageBlocks message).foldl (fun h block => compress block h) initial).words.get i := by
  let args := snapshot s count
  have input : readBlocks args.data.toArray count.toNat = messageBlocks message := by
    rw [extent]
    apply readBlocks_prefix
    · rw [Vector.size_toArray]
      change 128 * count.toNat = _
      rw [extent]
    · intro j fit
      have inside : j < 128 * count.toNat := by simpa only [args, Vector.size_toArray] using fit
      rw [getElem!_pos args.data.toArray j fit]
      apply UInt8.toBitVec_inj.mp
      have raw : args.data.toArray[j].toBitVec = args.data[j].toBitVec := rfl
      exact raw.trans ((show args.data[j].toBitVec = _ by
        change (readBytes s.mem (s.reg 11#5) (128 * count.toNat))[j].toBitVec = _
        simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]).trans (bytes ⟨j, inside⟩))
  have effect := (subcall.reference i).2
  change _ = (compressBlocks (readState args.state) (readBlocks args.data.toArray count.toNat)).words.get i at effect
  rw [input, show readState args.state = initial from iv] at effect
  exact effect

end Crypto.SHA512Blocks.RISCV64
