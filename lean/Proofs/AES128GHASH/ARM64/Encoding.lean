import Proofs.AES128GHASH.ARM64.Outer
import Proofs.AES128CTR.CounterEncoding

namespace AES128GHASH.ARM64

open EthLib.Base.ByteOrder (ofBE)
open Crypto.AES128CTR (readCounter readCounter_block CounterWords)

def bytesAt (m : Arm64.Memory) (p : BitVec 64) (i : Nat) : UInt8 :=
  UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i))

def blockOfBytes (byte : Fin 16 → UInt8) : Block :=
  BitVec.ofNat 128 (ofBE (List.ofFn byte))

theorem limbsAt_bytes (m : Arm64.Memory) (p : BitVec 64) :
    (limbsAt m p).pack = blockOfBytes (fun i => bytesAt m p i.val) := by
  let src := readCounter m p
  have magnitude := src.value_of_block
  rw [readCounter_block] at magnitude
  change ofBE ((Vector.ofFn (fun i : Fin 16 => bytesAt m p i.val)).toList) = src.value at magnitude
  have listEq : (Vector.ofFn (fun i : Fin 16 => bytesAt m p i.val)).toList =
      List.ofFn (fun i : Fin 16 => bytesAt m p i.val) := Vector.toList_ofFn
  unfold blockOfBytes
  rw [← listEq, magnitude]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt src.value_lt]
  change (src.high ++ src.low).toNat = src.value
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt src.low.isLt, Nat.shiftLeft_eq]
  rfl

theorem limbsAt_congr {a b : Arm64.Memory} {p : BitVec 64}
    (same : ∀ i < 16, a.read8 (p + BitVec.ofNat 64 i) = b.read8 (p + BitVec.ofNat 64 i)) :
    (limbsAt a p).pack = (limbsAt b p).pack := by
  rw [limbsAt_bytes, limbsAt_bytes]
  congr 1
  funext i
  unfold bytesAt
  rw [same i.val i.isLt]

#print axioms limbsAt_bytes
end AES128GHASH.ARM64
