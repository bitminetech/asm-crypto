import Proofs.SHA512Block.X86SeedFinalDigest
import Proofs.ARM64.ImportedPaddingFinish

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (rev64_byte)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_byte)
open Crypto.Reference.SHA512Block (State Word)
open EthLib.Base.ByteOrder (toBE getElem_toBE)

private theorem swapWord (value : Word) : Value.bswap .q value = Arm64.rev64 value := by
  unfold Value.bswap Value.byteRev Arm64.rev64
  simp only [Value.trunc_q, Size.bytes, show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,
    List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  interval_cases i <;> simp (config := {decide := true})

private theorem digestOctet (w : Word) (j : Fin 8) :
    w.extractLsb' (8 * (7 - j.val)) 8 = (toBE 8 w.toNat)[j.val].toBitVec := by
  rw [getElem_toBE]
  apply BitVec.eq_of_toNat_eq
  have scale : (256 : Nat) ^ (7 - j.val) = 2 ^ (8 * (7 - j.val)) := by rw [Nat.pow_mul]
  change (w.toNat >>> (8 * (7 - j.val))) % 256 =
    (w.toNat / 256 ^ (7 - j.val) % 256) % 256
  rw [Nat.mod_mod, scale, Nat.shiftRight_eq_div_pow]

theorem finalEmit_reference (s : Cpu) (live : s.ms = none)
    (separate : ∀ i j : Fin 8, 64 ≤ (digestAddress s i.val + BitVec.ofNat 64 j.val - s.regs.get .rbp).toNat)
    (ref : State) (words : ∀ i : Fin 8, s.mem.readSize .q (digestAddress s i.val) = ref.words.get i)
    (i : Fin 64) :
    (run finalEmitCode s).mem.read (s.regs.get .rbp + BitVec.ofNat 64 i.val) = ref.bytes[i.val].toBitVec := by
  let limb : Fin 8 := ⟨i.val / 8, by have := i.isLt; omega⟩
  let octet : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have decomposition : 8 * limb.val + octet.val = i.val := by dsimp [limb, octet]; omega
  have addr : s.regs.get .rbp + BitVec.ofNat 64 (8 * limb.val) + BitVec.ofNat 64 octet.val =
      s.regs.get .rbp + BitVec.ofNat 64 i.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, decomposition]
  let out := run finalEmitCode s
  have view := finalEmit_effect s live separate
  change (byteView out.mem).read8 (s.regs.get .rbp + BitVec.ofNat 64 i.val) = _
  have word := writeWords_word (byteView s.mem) (s.regs.get .rbp) (digestValue s) 8 limb.val limb.isLt (by decide)
  rw [← addr, ← read64_byte _ _ octet, show byteView out.mem = _ from view.memory, word,
    digestValue, words, swapWord, rev64_byte, digestOctet]
  unfold State.bytes
  simp only [Vector.getElem_ofFn]
  change (toBE 8 (ref.words.get limb).toNat)[octet.val].toBitVec =
    (toBE 8 ref.words[limb.val]!.toNat)[octet.val]!.toBitVec
  rw [getElem!_pos ref.words limb.val limb.isLt, getElem!_pos _ octet.val octet.isLt]
  rfl

end Crypto.SHA512Block.X86_64
