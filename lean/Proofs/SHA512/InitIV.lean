import Reference.SHA512
import Models.SHA512InitImage
import EthLib.Base.ByteOrder
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512

abbrev derivedIV (i : Fin 8) := Crypto.Reference.sha512Init.1 i

private def wordAt (bytes : Array UInt8) (i : Fin 8) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 8).foldl
    (fun acc k => acc + bytes[8 * i.val + k]!.toNat * 256 ^ k) 0)

private def floors : Vector Nat 8 := #v[0x16a09e667f3bcc908, 0x1bb67ae8584caa73b, 0x23c6ef372fe94f82b, 0x2a54ff53a5f1d36f1, 0x3510e527fade682d1, 0x39b05688c2b3e6c1f, 0x41f83d9abfb41bd6b, 0x45be0cd19137e2179]

private theorem floors_exact (i : Fin 8) : floors.get i = Nat.sqrt (((#v[2, 3, 5, 7, 11, 13, 17, 19] : Vector Nat 8).get) i * 2 ^ 128) := by
  apply Nat.eq_sqrt.mpr
  have bounds : ∀ j : Fin 8, floors.get j * floors.get j ≤ ((#v[2, 3, 5, 7, 11, 13, 17, 19] : Vector Nat 8).get) j * 2 ^ 128 ∧
      ((#v[2, 3, 5, 7, 11, 13, 17, 19] : Vector Nat 8).get) j * 2 ^ 128 < (floors.get j + 1) * (floors.get j + 1) := by decide +kernel
  exact bounds i

set_option maxRecDepth 8192 in
theorem pools_derived : ∀ i, wordAt ARM64IV i = derivedIV i ∧
    wordAt X86IV i = derivedIV i ∧ wordAt RISCV64IV i = derivedIV i := by
  intro i
  have scaled : derivedIV i = BitVec.ofNat 64 (floors.get i) := by
    exact congrArg (BitVec.ofNat 64) (floors_exact i).symm
  rw [scaled]
  have checked : ∀ j : Fin 8, wordAt ARM64IV j = BitVec.ofNat 64 (floors.get j) ∧
      wordAt X86IV j = BitVec.ofNat 64 (floors.get j) ∧
      wordAt RISCV64IV j = BitVec.ofNat 64 (floors.get j) := by decide +kernel
  exact checked i


/-- Interpret the eight-byte state word with the pinned EthLib byte layout. -/
def ethlibWordAt (bytes : Array UInt8) (i : Fin 8) : BitVec 64 :=
  BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofLE
    (Vector.ofFn fun k : Fin 8 => bytes[8 * i.val + k.val]!))

set_option maxRecDepth 8192 in
theorem pools_ethlib : ∀ i, ethlibWordAt ARM64IV i = derivedIV i ∧
    ethlibWordAt X86IV i = derivedIV i ∧ ethlibWordAt RISCV64IV i = derivedIV i := by
  intro i
  have checked : ∀ j : Fin 8,
    ethlibWordAt ARM64IV j = wordAt ARM64IV j ∧
    ethlibWordAt X86IV j = wordAt X86IV j ∧
    ethlibWordAt RISCV64IV j = wordAt RISCV64IV j := by decide +kernel
  obtain ⟨arm, x86, rv⟩ := pools_derived i
  exact ⟨(checked i).1.trans arm, (checked i).2.1.trans x86, (checked i).2.2.trans rv⟩


open Crypto.HMACSHA256.ARM64 (read64_byte)

def ivWords : Vector (BitVec 64) 8 := #v[
  0x6a09e667f3bcc908#64, 0xbb67ae8584caa73b#64, 0x3c6ef372fe94f82b#64, 0xa54ff53a5f1d36f1#64,
  0x510e527fade682d1#64, 0x9b05688c2b3e6c1f#64, 0x1f83d9abfb41bd6b#64, 0x5be0cd19137e2179#64]

theorem target_iv_bytes : X86IV = ARM64IV ∧ RISCV64IV = ARM64IV := by decide +kernel

theorem iv_words : ∀ i : Fin 8, ethlibWordAt ARM64IV i = ivWords.get i := by decide +kernel

theorem iv_word_bytes : ∀ (i j : Fin 8),
    (ivWords.get i).extractLsb' (8 * j.val) 8 = ARM64IV[8 * i.val + j.val]!.toBitVec := by decide +kernel

theorem read_iv (m : Arm64.Memory) (base : BitVec 64)
    (loaded : ∀ j : Fin 64, m.read8 (base + BitVec.ofNat 64 j.val) = ARM64IV[j.val]!.toBitVec)
    (i : Fin 8) : m.read64 (base + BitVec.ofNat 64 (8 * i.val)) = derivedIV i := by
  rw [← (pools_ethlib i).1, iv_words]
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  let j : Fin 8 := ⟨bit / 8, by omega⟩
  have bounded : 8 * i.val + j.val < 64 := by have := i.isLt; have := j.isLt; omega
  have octet := read64_byte m (base + BitVec.ofNat 64 (8 * i.val)) j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, loaded ⟨_, bounded⟩, ← iv_word_bytes i j] at octet
  have observed := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8)) octet
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 8), decide_true, Bool.true_and] at observed
  have index : 8 * j.val + bit % 8 = bit := by dsimp [j]; omega
  rwa [index] at observed


end Crypto.SHA512
