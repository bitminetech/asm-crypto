import Proofs.Secp256k1Sign.Nonce
import Proofs.HMACSHA256.EncodedByteList
import Proofs.ARM64.ImportedExit
import Proofs.KzgFrFromDigest.Encoding

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside read64_byte)
open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)
open EthLib.Cryptography.Hash.Hmac (hmac32 hmac_size)
open EthLib.Base.ByteOrder (ofBE)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

def BytesAt (m : Memory) (p : BitVec 64) (b : ByteArray) : Prop :=
  ∀ i : Fin b.size, m.read8 (p + BitVec.ofNat 64 i.val) = b[i.val]!.toBitVec

def tagWords (m : Memory) (p : BitVec 64) (i : Nat) : BitVec 64 :=
  m.read64 (p + BitVec.ofNat 64 (8 * i))

def copyTag (m : Memory) (sp : BitVec 64) (key : Bool) :=
  writeWords m (sp + if key then 24#64 else 88#64) (tagWords m (sp + 392#64)) 4

/-- x86-64 and RISC-V alternate reads and writes. The destination
    always precedes the tag, including when the message's V is updated. -/
def streamTag (m : Memory) (sp : BitVec 64) (key : Bool) : Nat → Memory
  | 0 => m
  | i+1 =>
    let u := streamTag m sp key i
    u.write64 (sp + (if key then 24#64 else 88#64) + BitVec.ofNat 64 (8 * i))
      (u.read64 (sp + 392#64 + BitVec.ofNat 64 (8 * i)))

theorem stream_eq (m : Memory) (sp : BitVec 64) (key : Bool) (n : Nat) (hn : n ≤ 4) :
    streamTag m sp key n =
      writeWords m (sp + if key then 24#64 else 88#64) (tagWords m (sp + 392#64)) n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    let p := sp + if key then 24#64 else 88#64
    let source := sp + 392#64
    have same : (writeWords m p (tagWords m source) i).read64 (source + BitVec.ofNat 64 (8 * i)) =
        m.read64 (source + BitVec.ofNat 64 (8 * i)) := by
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      apply writeWords_outside
      unfold p source
      have := j.isLt
      cases key <;> simp only [Bool.false_eq_true,if_true,if_false] <;> bv_omega
    rw [streamTag,ih (by omega),writeWords]
    rw [same]
    rfl

theorem tag_copied (m : Memory) (sp : BitVec 64) (key : Bool) :
    memoryBytes32 (copyTag m sp key) (sp + if key then 24#64 else 88#64) =
      memoryBytes32 m (sp + 392#64) := by
  apply Vector.ext
  intro i hi
  let k : Fin 8 := ⟨i%8,by omega⟩
  have octet := writeWords_byte m (sp + if key then 24#64 else 88#64) (tagWords m (sp + 392#64))
    4 (i/8) k (by omega) (by decide)
  have atByte : 8 * (i/8) + k.val = i := by dsimp [k];omega
  rw [tagWords,read64_byte] at octet
  have addr (q : BitVec 64) :
      q + BitVec.ofNat 64 (8 * (i/8)) + BitVec.ofNat 64 k.val = q + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add,atByte]
  rw [addr,addr] at octet
  simpa only [memoryBytes32,Vector.getElem_ofFn,copyTag] using octet

theorem tag_outside (m : Memory) (sp : BitVec 64) (key : Bool) (q : BitVec 64)
    (h : 32 ≤ (q - (sp + if key then 24#64 else 88#64)).toNat) :
    (copyTag m sp key).cells q = m.cells q := writeWords_outside _ _ _ _ _ h

theorem tag_bytes (m : Memory) (p : BitVec 64) (c : Mac)
    (h : memoryBytes32 m p = (hmac32 c.k c.m).map UInt8.toBitVec) : BytesAt m p c.tag := by
  intro i
  have n : i.val < 32 := by rw [← hmac_size c.k c.m]; exact i.isLt
  have byte := congrArg (fun v : Vector (BitVec 8) 32 => v[i.val]) h
  simp only [memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at byte
  rw [byte,getElem!_pos c.tag i.val i.isLt]
  rfl

theorem tag_value (m : Memory) (p : BitVec 64) (c : Mac)
    (h : memoryBytes32 m p = (hmac32 c.k c.m).map UInt8.toBitVec) :
    digestValue (digestAt m p) = ofBE c.tag.data.toList := by
  have eq : digestAt m p = hmac32 c.k c.m := by
    apply Vector.ext
    intro i hi
    have byte := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) h
    simp only [memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at byte
    simp [digestAt,octets,byte]
  rw [eq]
  rfl

structure MacFrame (m : Memory) (sp : BitVec 64) (c : Mac) : Prop where
  key : EncodedByteList m sp c.key
  message : EncodedByteList m (sp + 64#64) c.message
  capacity : m.read64 (sp + 192#64) = 200#64

theorem mac_frame {m : Memory} {sp : BitVec 64} {c : Mac}
    (size : m.read64 sp = 56#64) (off : m.read64 (sp + 8#64) = 24#64)
    (count : m.read64 (sp + 16#64) = 32#64) (len : c.k.size = 32)
    (key : BytesAt m (sp + 24#64) c.k)
    (total : m.read64 (sp + 64#64) = 128#64) (start : m.read64 (sp + 72#64) = 24#64)
    (num : m.read64 (sp + 80#64) = BitVec.ofNat 64 c.m.size)
    (payload : BytesAt m (sp + 88#64) c.m)
    (scratch : m.read64 (sp + 192#64) = 200#64) : MacFrame m sp c := by
  refine ⟨⟨size,off,?_,?_⟩,⟨total,?_,?_,?_⟩,scratch⟩
  · change _ = BitVec.ofNat 64 c.k.size
    rw [len];exact count
  · intro i
    simpa only [Mac.key,BitVec.ofNat_add,BitVec.add_assoc] using key i
  · rw [BitVec.add_assoc];exact start
  · rw [BitVec.add_assoc];exact num
  · intro i
    change m.read8 (sp + 64#64 + BitVec.ofNat 64 (24+i.val)) = _
    rw [BitVec.ofNat_add,← BitVec.add_assoc (sp + 64#64),BitVec.add_assoc sp 64#64]
    exact payload i

end Crypto.Secp256k1.Sign
