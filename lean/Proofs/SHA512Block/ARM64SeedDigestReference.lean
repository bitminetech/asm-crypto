import Proofs.SHA512Block.ARM64SeedDigestLoop
import Proofs.ARM64.ImportedPaddingFinish

namespace Crypto.SHA512Block.ARM64

open Crypto.Reference.SHA512Block (State Word)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.ARM64.Imported (rev64_byte)
open EthLib.Base.ByteOrder (toBE getElem_toBE)

private theorem outputOctet (w : Word) (j : Fin 8) :
    w.extractLsb' (8 * (7 - j.val)) 8 = (toBE 8 w.toNat)[j.val].toBitVec := by
  rw [getElem_toBE]
  apply BitVec.eq_of_toNat_eq
  have scale : (256 : Nat) ^ (7 - j.val) = 2 ^ (8 * (7 - j.val)) := by rw [Nat.pow_mul]
  change (w.toNat >>> (8 * (7 - j.val))) % 256 =
    (w.toNat / 256 ^ (7 - j.val) % 256) % 256
  rw [Nat.mod_mod, scale, Nat.shiftRight_eq_div_pow]

theorem emitDigest_reference (s : Arm64.State) (ready : DigestOutputGrant s) (state : State)
    (words : ∀ i : Fin 8, s.mem.read64 (s.readReg64 .x19 + wordOffset i.val) = state.words.get i)
    (i : Fin 64) :
    (emitDigest s 8).mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 i.val) = state.bytes[i.val].toBitVec := by
  let limb : Fin 8 := ⟨i.val / 8, by have := i.isLt; omega⟩
  let octet : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have decomposition : 8 * limb.val + octet.val = i.val := by dsimp [limb, octet]; omega
  have address : (s.readReg64 .x20 + wordOffset limb.val) + BitVec.ofNat 64 octet.val =
      s.readReg64 .x20 + BitVec.ofNat 64 i.val := by
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add, decomposition]
  rw [← address, ← read64_byte _ _ octet, emitDigest_words s ready limb,
    serializedWord, rev64_byte, words, outputOctet]
  unfold State.bytes
  simp only [Vector.getElem_ofFn]
  change (toBE 8 (state.words.get limb).toNat)[octet.val].toBitVec =
    (toBE 8 state.words[limb.val]!.toNat)[octet.val]!.toBitVec
  rw [getElem!_pos state.words limb.val limb.isLt, getElem!_pos _ octet.val octet.isLt]
  rfl

end Crypto.SHA512Block.ARM64
