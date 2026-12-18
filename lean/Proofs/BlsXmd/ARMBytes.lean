import Proofs.BlsXmd.ARMXor
import Proofs.BlsXmd.Layout
import Proofs.HMACSHA256.EncodedByteList

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords_perm writeWords_word)
open Crypto.Reference (ByteList)

/-- A memory change confined to a single (possibly empty) interval. -/
structure Writes (m t : Memory) (p : Address) (n : Nat) : Prop where
  read : ∀ q k, m.canRead q k = true → t.canRead q k = true
  write : ∀ q k, t.canWrite q k = m.canWrite q k
  perm : ∀ q, t.perm q = m.perm q
  cells : ∀ q, (∀ i < n, q ≠ addr p i) → t.cells q = m.cells q

variable {m t u : Memory} {p q : Address} {a b : ByteArray} {n k i j : Nat}

theorem addr_add (p : Address) (i j : Nat) : addr (addr p i) j = addr p (i+j) := by
  rw [addr,addr,addr,BitVec.add_assoc,BitVec.ofNat_add]

theorem addr_neq (p : Address) (ne : i ≠ j) (l : i < 2^64) (r : j < 2^64) :
    addr p i ≠ addr p j := by
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact addr_ne p h r
  · exact Ne.symm (addr_ne p h l)

theorem Writes.words (m : Memory) (p : Address) (f : Nat → Address) (n : Nat) :
    Writes m (writeWords m p f n) p (8*n) := by
  refine ⟨writeWords_canRead m p f n,writeWords_canWrite m p f n,writeWords_perm m p f n,?_⟩
  intro q away
  apply writeWords_outside
  by_contra! h
  apply away _ h
  rw [addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel]

theorem Writes.byte (m : Memory) (p : Address) (v : BitVec 8) :
    Writes m (m.write8 p v) p 1 := by
  refine ⟨canRead_write8 m p v,canWrite_write8 m p v,fun q => perm_write8 m p q v,?_⟩
  intro q away
  apply cells_write8_outside
  simpa [addr] using away 0 (by decide)

theorem Writes.word (m : Memory) (p v : Address) :
    Writes m (m.write64 p v) p 8 := by
  simpa [writeWords] using Writes.words m p (fun _ => v) 1

theorem Writes.join (first : Writes m t p n) (next : Writes t u (addr p n) k) :
    Writes m u p (n+k) := by
  refine ⟨fun q i r => next.read _ _ (first.read _ _ r),
    fun q i => (next.write q i).trans (first.write q i),
    fun q => (next.perm q).trans (first.perm q),?_⟩
  intro q away
  rw [next.cells q (by intro i hi;rw [addr_add];exact away _ (by omega))]
  exact first.cells q (fun i hi => away i (by omega))

theorem Writes.keep (h : Writes m t p n) (data : Holds m q a)
    (sep : ∀ i < a.size, ∀ j < n, addr q i ≠ addr p j) : Holds t q a := by
  intro i
  rw [← data i,Memory.read8,Memory.read8,h.cells _ (sep i.val i.isLt)]

theorem Writes.before (h : Writes m t (addr p n) k) (data : Holds m p a)
    (fits : a.size ≤ n) (small : n+k ≤ 2^64) : Holds t p a := by
  apply h.keep data
  intro i hi j hj
  rw [addr_add]
  exact addr_ne p (by omega) (by omega)

theorem Writes.after (h : Writes m t p n) (data : Holds m (addr p k) a)
    (fits : n ≤ k) (small : k+a.size ≤ 2^64) : Holds t (addr p k) a := by
  apply h.keep data
  intro i hi j hj
  rw [addr_add]
  exact Ne.symm (addr_ne p (by omega) (by omega))

theorem Holds.append (left : Holds m p a) (right : Holds m (addr p a.size) b) :
    Holds m p (a ++ b) := by
  intro i
  have hi : i.val < a.size+b.size := by rw [← ByteArray.size_append];exact i.isLt
  by_cases h : i.val < a.size
  · rw [ByteArray.getElem_append_left h]
    exact left ⟨_,h⟩
  · rw [ByteArray.getElem_append_right (by omega)]
    have r := right ⟨i.val-a.size,by omega⟩
    simp only [addr_add,Nat.add_sub_of_le (show a.size ≤ i.val by omega)] at r
    exact r

theorem Holds.take (data : Holds m p a) (n : Nat) : Holds m p (a.extract 0 n) := by
  intro i
  have hi : i.val < a.size := by
    have e : (a.extract 0 n).size ≤ a.size := by rw [ByteArray.size_extract];omega
    exact Nat.lt_of_lt_of_le i.isLt e
  simp only [ByteArray.getElem_extract,Nat.zero_add]
  exact data ⟨_,by omega⟩

theorem Holds.of_encoded {v : ByteList} (h : EncodedByteList m p v) :
    Holds m (addr p v.offset) v.bytes := by
  intro i
  rw [addr_add,addr,h.bytes i,getElem!_pos v.bytes i.val i.isLt]

theorem Holds.encoded {v : ByteList}
    (data : Holds m (addr p v.offset) v.bytes)
    (size : m.read64 p = BitVec.ofNat 64 v.size)
    (off : m.read64 (p+8) = BitVec.ofNat 64 v.offset)
    (count : m.read64 (p+16) = BitVec.ofNat 64 v.bytes.size) :
    EncodedByteList m p v := by
  refine ⟨size,off,count,?_⟩
  intro i
  have x := data i
  rw [addr_add] at x
  rw [getElem!_pos v.bytes i.val i.isLt]
  exact x

theorem Prefix.frame {dst : Bool} {s out : CPU} (path : Prefix dst s out n i) :
    Writes s.mem out.mem (s.readReg64 .x10) i :=
  ⟨path.readable,path.writable,path.perms,path.outside⟩

theorem Prefix.copy {dst : Bool} {s out : CPU} (path : Prefix dst s out a.size a.size)
    (data : Holds s.mem (s.readReg64 (source dst)) a) :
    Holds out.mem (s.readReg64 .x10) a :=
  fun i => (path.payload i.val i.isLt).trans (data i)

#print axioms addr_add
#print axioms addr_neq
#print axioms Writes.words
#print axioms Writes.byte
#print axioms Writes.word
#print axioms Writes.join
#print axioms Writes.keep
#print axioms Writes.before
#print axioms Writes.after
#print axioms Holds.append
#print axioms Holds.take
#print axioms Holds.of_encoded
#print axioms Holds.encoded
#print axioms Prefix.frame
#print axioms Prefix.copy

end Crypto.BlsXmd.ARM64
