import Proofs.HKDFSHA256.ExpandLoop
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.HKDFSHA256

open Crypto.Reference Crypto.HMACSHA256 EthLib.Cryptography.Hash

/-- The previous digest is absent at iteration zero. Every later iteration
uses the entire previous digest, including when the requested output ends
partway through the current digest. -/
theorem previous_size (prk info : ByteArray) (iteration : Nat) :
    (Hkdf.block prk info iteration).size = if iteration = 0 then 0 else 32 := by
  cases iteration with
  | zero => rfl
  | succ i => simp [Hkdf.block, Hmac.hmac_size]

theorem expand_message_offsets (prk info : ByteArray) (iteration : Nat) :
    (if iteration = 0 then 56 else 24) + 64 + (Hkdf.block prk info iteration).size = 120 := by
  rw [previous_size]
  split <;> decide

/-- Map the differently placed first and subsequent inner requests to the
same portable representation. The post-header info and counter retain
their addresses across iterations. -/
theorem encoded_hkdf_inner (m : Arm64.Memory) (base : BitVec 64)
    (prk info : ByteList) (iteration capacity : Nat)
    (size : m.read64 base = BitVec.ofNat 64 (capacity - 8))
    (offset : m.read64 (base + 8#64) = BitVec.ofNat 64 (if iteration = 0 then 56 else 24))
    (count : m.read64 (base + 16#64) =
      BitVec.ofNat 64 (64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1)))
    (pad : ∀ i : Fin 64,
      m.read8 (base + BitVec.ofNat 64 (if iteration = 0 then 56 else 24) + BitVec.ofNat 64 i.val) =
        (Hmac.xorPad (Hmac.blockKey prk.bytes) Hmac.IPAD)[i.val]!.toBitVec)
    (previous : ∀ i : Fin (Hkdf.block prk.bytes info.bytes iteration).size,
      m.read8 (base + 88#64 + BitVec.ofNat 64 i.val) = (Hkdf.block prk.bytes info.bytes iteration)[i.val]!.toBitVec)
    (payload : ∀ i : Fin info.bytes.size,
      m.read8 (base + 120#64 + BitVec.ofNat 64 i.val) = info.bytes[i.val]!.toBitVec)
    (counter : m.read8 (base + 120#64 + BitVec.ofNat 64 info.bytes.size) = (UInt8.ofNat (iteration + 1)).toBitVec) :
    EncodedByteList m base (hkdfBlockInner prk info iteration capacity) := by
  refine ⟨size, offset, count.trans (congrArg (BitVec.ofNat 64) (hkdfBlockInner_size ..)).symm, ?_⟩
  let pos := if iteration = 0 then 56 else 24
  let padding := Hmac.xorPad (Hmac.blockKey prk.bytes) Hmac.IPAD
  let prev := Hkdf.block prk.bytes info.bytes iteration
  let n : ByteArray := ⟨#[UInt8.ofNat (iteration + 1)]⟩
  have paddingSize : padding.size = 64 := by simp [padding, Hmac.xorPad_size, Hmac.blockKey_size, Sha256.BLOCK_SIZE_BYTES]
  have atInfo : (base + BitVec.ofNat 64 pos + BitVec.ofNat 64 padding.size) + BitVec.ofNat 64 prev.size =
      base + 120#64 := by
    rw [paddingSize, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      ← Nat.add_assoc, show pos + 64 + prev.size = 120 from expand_message_offsets _ _ _]
  have previousAt (i : Fin prev.size) :
      m.read8 ((base + BitVec.ofNat 64 pos + BitVec.ofNat 64 padding.size) + BitVec.ofNat 64 i.val) =
        prev[i.val]!.toBitVec := by
    by_cases first : iteration = 0
    · have h := i.isLt
      change i.val < (Hkdf.block prk.bytes info.bytes iteration).size at h
      simp [first, Hkdf.block] at h
    · simpa [pos, if_neg first, paddingSize, BitVec.add_assoc] using previous i
  have counterAt (i : Fin n.size) :
      m.read8 ((base + 120#64 + BitVec.ofNat 64 info.bytes.size) + BitVec.ofNat 64 i.val) =
        n[i.val]!.toBitVec := by
    have exactlyOne : n.size = 1 := rfl
    have hi : i.val < 1 := by simpa only [exactlyOne] using i.isLt
    have izero : i.val = 0 := by omega
    simpa [n, izero] using counter
  intro i
  change m.read8 (base + BitVec.ofNat 64 (pos + i.val)) = (padding ++ (prev ++ info.bytes ++ n))[i.val]!.toBitVec
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  apply appended_bytes m (base + BitVec.ofNat 64 pos) padding (prev ++ info.bytes ++ n)
  · intro j
    exact pad ⟨j.val, by simpa only [paddingSize] using j.isLt⟩
  · intro j
    let k : Fin (prev ++ (info.bytes ++ n)).size :=
      ⟨j.val, by simpa only [← ByteArray.append_assoc] using j.isLt⟩
    have bytes := appended_bytes m _ prev (info.bytes ++ n) previousAt (fun i => by
      rw [atInfo]
      exact appended_bytes _ _ info.bytes n payload counterAt i) k
    have assoc : (prev ++ (info.bytes ++ n))[j.val]!.toBitVec =
        (prev ++ info.bytes ++ n)[j.val]!.toBitVec :=
      congrArg (fun a : ByteArray => a[j.val]!.toBitVec) (ByteArray.append_assoc ..).symm
    exact bytes.trans assoc

theorem encoded_hkdf_output (m : Arm64.Memory) (base : BitVec 64) (prk info : ByteList)
    (length capacity : Nat)
    (size : m.read64 base = BitVec.ofNat 64 capacity)
    (offset : m.read64 (base + 8#64) = 24#64)
    (count : m.read64 (base + 16#64) = BitVec.ofNat 64 length)
    (payload : ∀ i : Fin length, m.read8 (base + 24#64 + BitVec.ofNat 64 i.val) =
      (hkdfExpandBytes prk.bytes info.bytes length)[i.val]!.toBitVec) :
    EncodedByteList m base ⟨capacity, 24, hkdfExpandBytes prk.bytes info.bytes length⟩ := by
  have exactLength := hkdfExpandBytes_size prk.bytes info.bytes length
  refine ⟨size, offset, count.trans (congrArg (BitVec.ofNat 64) exactLength).symm, ?_⟩
  intro i
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact payload ⟨i.val, by simpa only [exactLength] using i.isLt⟩

end Crypto.HKDFSHA256
