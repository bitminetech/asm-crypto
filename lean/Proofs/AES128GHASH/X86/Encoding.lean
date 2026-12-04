import Reference.AES128GHASH
import Proofs.AES128CTR.CounterEncoding
import Proofs.X86_64.Memory64

namespace AES128GHASH.X86_64

open X86
open EthLib.Base.ByteOrder (ofBE)
open Crypto.AES128CTR (readCounter readCounter_block CounterWords)
open Crypto.X86_64 (byteView byteView_read64)

theorem reverseWord (value : Val) : Value.bswap .q value = Arm64.rev64 value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.bswap, Value.byteRev, Value.trunc_q, Size.bytes, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Arm64.rev64]
  interval_cases i <;> simp (config := {decide := true})
  all_goals
    simp only [← BitVec.getLsbD_eq_getElem]
    repeat' first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb']
    simp (config := {decide := true})

def bytesAt (m : Mem) (p : Val) (i : Nat) : UInt8 :=
  UInt8.ofBitVec (m.read (p + BitVec.ofNat 64 i))

def limbsAt (m : Mem) (p : Val) : Limbs :=
  ⟨Value.bswap .q (m.readSize .q p), Value.bswap .q (m.readSize .q (p + 8#64))⟩

def blockOfBytes (byte : Fin 16 → UInt8) : Block :=
  BitVec.ofNat 128 (ofBE (List.ofFn byte))

theorem limbsAt_bytes (m : Mem) (p : Val) :
    (limbsAt m p).pack = blockOfBytes (fun i => bytesAt m p i.val) := by
  let src := readCounter (byteView m) p
  have magnitude := src.value_of_block
  rw [readCounter_block] at magnitude
  change ofBE ((Vector.ofFn (fun i : Fin 16 => bytesAt m p i.val)).toList) = src.value at magnitude
  have listed : (Vector.ofFn (fun i : Fin 16 => bytesAt m p i.val)).toList =
      List.ofFn (fun i : Fin 16 => bytesAt m p i.val) := Vector.toList_ofFn
  unfold blockOfBytes
  rw [← listed, magnitude]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt src.value_lt]
  have words : limbsAt m p = ⟨src.high, src.low⟩ := by
    simp only [limbsAt, reverseWord, src, readCounter, byteView_read64]
  rw [words]
  change (src.high ++ src.low).toNat = src.value
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt src.low.isLt, Nat.shiftLeft_eq]
  rfl

theorem limbsAt_congr {a b : Mem} {p : Val}
    (same : ∀ i < 16, a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i)) :
    (limbsAt a p).pack = (limbsAt b p).pack := by
  rw [limbsAt_bytes, limbsAt_bytes]
  congr 1
  funext i
  unfold bytesAt
  rw [same i.val i.isLt]

#print axioms limbsAt_bytes
end AES128GHASH.X86_64
