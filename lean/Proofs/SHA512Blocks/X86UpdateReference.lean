import Proofs.SHA512Blocks.X86Subcall
import Proofs.SHA512Blocks.MessageBlocks

namespace Crypto.SHA512Blocks.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20 (readBytes)
open Crypto.Reference.SHA512Block (compress initial)
open Crypto.Reference.SHA512Blocks (readBlocks)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.SHA512Block.X86_64 (inputHash hashAddress)

set_option maxRecDepth 8192 in
theorem Subcall.messagePrefix {s : Cpu} {count : Val} (subcall : Subcall s count) (message : Array UInt8)
    (extent : count.toNat = message.size / 128)
    (bytes : ∀ j : Fin (128 * count.toNat), (byteView s.mem).read8 ((addresses s).data + BitVec.ofNat 64 j.val) =
      message[j.val]!.toBitVec)
    (iv : inputHash s = initial) (i : Fin 8) :
    (returned count.toNat s).mem.readSize .q (hashAddress s + BitVec.ofNat 64 (8 * i.val)) =
      ((messageBlocks message).foldl (fun h block => compress block h) initial).words.get i := by
  let args := snapshot s count
  have input : argumentBlocks args = messageBlocks message := by
    change readBlocks args.data.toArray count.toNat = _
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
        change (readBytes (byteView s.mem) (addresses s).data (128 * count.toNat))[j].toBitVec = _
        simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]).trans (bytes ⟨j, inside⟩))
  have effect := subcall.result.digest i
  change _ = ((argumentBlocks args).foldl (fun h block => compress block h) (inputHash s)).words.get i at effect
  rw [input, iv] at effect
  exact effect

end Crypto.SHA512Blocks.X86_64
