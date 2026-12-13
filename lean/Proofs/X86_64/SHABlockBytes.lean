import Proofs.X86_64.SHABlock

namespace Crypto.X86_64.SHA

open EthLib.Cryptography.Hash.Sha256
open Crypto.ChaCha20

private def bytesLE (f : Nat → BitVec 8) (offset : Nat) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => (bytesLE f (offset + 1) n <<< 8) ||| (f offset).setWidth 64

private theorem readN_bytes (mem : X86.Mem) (a : X86.Val) (f : Nat → BitVec 8)
    (offset n : Nat) (h : ∀ i, i < n → mem.read (a + BitVec.ofNat 64 i) = f (offset + i)) :
    mem.readN a n = bytesLE f offset n := by
  induction n generalizing a offset with
  | zero => rfl
  | succ n ih =>
    have first : mem.read a = f offset := by simpa using h 0 (by omega)
    have rest (i : Nat) (inside : i < n) :
        mem.read (a + 1 + BitVec.ofNat 64 i) = f (offset + 1 + i) := by
      change mem.read (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      exact h (1 + i) (by omega)
    rw [X86.Mem.readN, bytesLE, first, ih (a + 1) (offset + 1) rest]

private def bytes128 (f : Nat → BitVec 8) : BitVec 128 :=
  ((bytesLE f 8 8).setWidth 128 <<< 64) ||| (bytesLE f 0 8).setWidth 128

private theorem read128_bytes (s : X86.Cpu) (a : X86.Val) (f : Nat → BitVec 8)
    (h : ∀ i, i < 16 → s.mem.read (a + BitVec.ofNat 64 i) = f i) :
    s.readMem128 a = bytes128 f := by
  unfold X86.Cpu.readMem128 X86.Cpu.readMem X86.Mem.readSize bytes128
  rw [show X86.Size.q.bytes = 8 by rfl]
  rw [readN_bytes s.mem a f 0 8 (by simpa using fun i hi => h i (by omega)),
    readN_bytes s.mem (a + 8) f 8 8]
  intro i hi
  change s.mem.read (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (8 + i) (by omega)

private def inputByte (s : X86.Cpu) (i : Nat) : BitVec 8 :=
  s.mem.read (s.regs.get .rdx + BitVec.ofNat 64 i)

def payloadBytes (s : X86.Cpu) : ByteArray :=
  ⟨(Array.range 64).map fun i => UInt8.ofNat (inputByte s i).toNat⟩

def inputBlock (s : X86.Cpu) : Vector (BitVec 32) 16 :=
  Spec.inputWords (payloadBytes s) 0

def shuffleMask : BitVec 128 := 0x0c0d0e0f08090a0b0405060700010203

private def wordBE (f : Nat → BitVec 8) (i : Nat) : BitVec 32 :=
  (f i).setWidth 32 <<< 24 ||| (f (i + 1)).setWidth 32 <<< 16 |||
    (f (i + 2)).setWidth 32 <<< 8 ||| (f (i + 3)).setWidth 32

set_option maxHeartbeats 1000000 in
theorem shuffle_bytes (f : Nat → BitVec 8) :
    X86.vshufbApply (bytes128 f) shuffleMask =
      X86.shaPack (wordBE f 12) (wordBE f 8) (wordBE f 4) (wordBE f 0) := by
  simp only [bytes128, bytesLE, shuffleMask, wordBE, X86.vshufbApply, X86.vshufbAux,
    Nat.reduceAdd]
  simp (config := {decide := true}) only [BitVec.reduceExtractLsb', BitVec.reduceToNat,
    Nat.reduceMul, Nat.reduceMod, if_false]
  unfold X86.shaPack
  bv_kernel

private theorem payloadByte (s : X86.Cpu) (j : Nat) (inside : j < 64) :
    BitVec.ofNat 32 (payloadBytes s)[j]!.toNat = (inputByte s j).setWidth 32 := by
  have bound : j < ((Array.range 64).map fun i => UInt8.ofNat (inputByte s i).toNat).size := by
    simpa only [Array.size_map, Array.size_range]
  rw [getElem!_pos (payloadBytes s) j (show j < (payloadBytes s).size from bound)]
  change BitVec.ofNat 32 ((Array.range 64).map fun i => UInt8.ofNat (inputByte s i).toNat)[j].toNat = _
  rw [Array.getElem_map, Array.getElem_range, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (show (inputByte s j).toNat < 2 ^ 8 from (inputByte s j).isLt)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

set_option maxHeartbeats 1000000 in
private theorem inputBlock_word (s : X86.Cpu) (i : Nat) (known : i < 16) :
    Spec.messageWord (inputBlock s) i = wordBE (inputByte s) (4 * i) := by
  rw [Spec.messageWord, dif_pos known]
  rw [inputBlock, Spec.inputWords, Vector.getElem_ofFn, Nat.zero_add]
  unfold Spec.inputWord wordBE
  rw [payloadByte s _ (by omega), payloadByte s _ (by omega), payloadByte s _ (by omega), payloadByte s _ (by omega)]

private theorem wordBE_offset (f : Nat → BitVec 8) (offset i : Nat) :
    wordBE (fun j => f (offset + j)) i = wordBE f (offset + i) := by
  simp only [wordBE, Nat.add_assoc]

private theorem fullLane_input (s : X86.Cpu) (g : Fin 16) (early : g.val < 4) :
    fullLane (inputBlock s) g.val =
      X86.shaPack (wordBE (inputByte s) (16 * g.val + 12))
        (wordBE (inputByte s) (16 * g.val + 8))
        (wordBE (inputByte s) (16 * g.val + 4))
        (wordBE (inputByte s) (16 * g.val)) := by
  let p := 4 * g.val
  have w0 : Spec.messageWord (inputBlock s) p = wordBE (inputByte s) (16 * g.val) := by
    rw [inputBlock_word s p (by dsimp [p]; omega), show 4 * p = 16 * g.val by simp [p, ← Nat.mul_assoc]]
  have w1 : Spec.messageWord (inputBlock s) (p + 1) = wordBE (inputByte s) (16 * g.val + 4) := by
    rw [inputBlock_word s (p + 1) (by dsimp [p]; omega), show 4 * (p + 1) = 16 * g.val + 4 by dsimp [p]; omega]
  have w2 : Spec.messageWord (inputBlock s) (p + 2) = wordBE (inputByte s) (16 * g.val + 8) := by
    rw [inputBlock_word s (p + 2) (by dsimp [p]; omega), show 4 * (p + 2) = 16 * g.val + 8 by dsimp [p]; omega]
  have w3 : Spec.messageWord (inputBlock s) (p + 3) = wordBE (inputByte s) (16 * g.val + 12) := by
    rw [inputBlock_word s (p + 3) (by dsimp [p]; omega), show 4 * (p + 3) = 16 * g.val + 12 by dsimp [p]; omega]
  change X86.shaPack (Spec.messageWord (inputBlock s) (p + 3)) (Spec.messageWord (inputBlock s) (p + 2))
    (Spec.messageWord (inputBlock s) (p + 1)) (Spec.messageWord (inputBlock s) p) = _
  rw [w0, w1, w2, w3]

theorem fetched_message (s : X86.Cpu) (g : Fin 16) (early : g.val < 4) (mask : s.getXmm .x8 = shuffleMask) :
    X86.vshufbApply (s.readMem128 (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val))) (s.getXmm .x8) =
      fullLane (inputBlock s) g.val := by
  let byte := fun i => inputByte s (16 * g.val + i)
  have bytes (i : Nat) (_ : i < 16) :
      s.mem.read (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val) + BitVec.ofNat 64 i) = byte i := by
    simp only [byte, inputByte, BitVec.ofNat_add, BitVec.add_assoc]
  rw [mask, read128_bytes _ _ byte bytes, shuffle_bytes, fullLane_input s g early]
  simp only [byte, wordBE_offset, Nat.add_zero]

def ImageLoaded (base : X86.Val) (s : X86.Cpu) : Prop :=
  ∀ offset, offset < image.size → s.mem.read (base + BitVec.ofNat 64 offset) = image[offset]!.toBitVec

private theorem constants_match (g : Fin 16) :
    bytes128 (fun i => image[constantsOffset + 16 * g.val + i]!.toBitVec) = keyGroup g := by
  fin_cases g <;> decide +kernel

theorem size_image : image.size = 0x500 := by decide +kernel

private theorem mask_match :
    bytes128 (fun i => image[byteSwapMaskOffset + i]!.toBitVec) = shuffleMask := by
  decide +kernel

theorem read_linked_mask (base : X86.Val) (s : X86.Cpu) (loaded : ImageLoaded base s) :
    s.readMem128 (base + BitVec.ofNat 64 byteSwapMaskOffset) = shuffleMask := by
  rw [read128_bytes _ _ (fun i => image[byteSwapMaskOffset + i]!.toBitVec), mask_match]
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact loaded _ (by simp only [byteSwapMaskOffset, size_image]; omega)

theorem constant_address (base : X86.Val) (g : Fin 16) :
    base + (BitVec.ofNat 64 (constantsOffset + 128)) + (BitVec.ofNat 64 (16 * g.val) - 128) =
      base + BitVec.ofNat 64 (constantsOffset + 16 * g.val) := by
  rw [BitVec.ofNat_add constantsOffset 128, BitVec.ofNat_add constantsOffset (16 * g.val),
    ← BitVec.add_assoc base, BitVec.add_assoc (base + BitVec.ofNat 64 constantsOffset),
    BitVec.add_comm (BitVec.ofNat 64 128)]
  change base + BitVec.ofNat 64 constantsOffset +
    (BitVec.ofNat 64 (16 * g.val) - BitVec.ofNat 64 128 + BitVec.ofNat 64 128) =
    base + (BitVec.ofNat 64 constantsOffset + BitVec.ofNat 64 (16 * g.val))
  rw [BitVec.sub_add_cancel, BitVec.add_assoc]

theorem fetched_words_of_image (base : X86.Val) (s : X86.Cpu)
    (loaded : ImageLoaded base s) (aligned : base.toNat % 16 = 0)
    (pool : s.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128))
    (mask : s.getXmm .x8 = shuffleMask) :
    FetchedWords s (inputBlock s) := by
  intro g
  rw [pool, constant_address]
  refine ⟨?_, ?_, fun early => fetched_message s g early mask⟩
  · unfold X86.aligned16
    apply beq_iff_eq.2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (base + BitVec.ofNat 64 (constantsOffset + 16 * g.val)).toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [constantsOffset, Nat.reducePow]
    omega
  · rw [read128_bytes _ _ (fun i => image[constantsOffset + 16 * g.val + i]!.toBitVec), constants_match]
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have bound := g.isLt
    exact loaded _ (by simp only [constantsOffset, size_image]; omega)

end Crypto.X86_64.SHA
