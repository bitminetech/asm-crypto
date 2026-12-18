import Proofs.BlsAggregate.Agreement
import Proofs.BlsG2Uncompress.ARMInfinityBytes
import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false
namespace Crypto.BlsAggregate

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Cryptography.Bls (BLSSignature)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure Header where
  base : Address
  size : Nat
  offset : Nat
  count : Nat

namespace Header

def read (m : Arm64.Memory) (base : Address) : Header :=
  ⟨base,(m.read64 base).toNat,(m.read64 (base+8#64)).toNat,(m.read64 (base+16#64)).toNat⟩

def region (h : Header) : Region := ⟨h.base,h.size⟩

structure Valid (h : Header) : Prop where
  valid : h.region.Valid
  baseAligned : h.base.toNat % 8 = 0
  offsetAligned : h.offset % 8 = 0
  afterHeader : 24 ≤ h.offset
  fits : h.offset + 96 * h.count ≤ h.size

def slot (h : Header) (i : Nat) := regionSlice h.region (h.offset + 96 * i) 96
def signatureAt (h : Header) (m : Arm64.Memory) (i : Nat) : BLSSignature := readMemoryBytes m (h.slot i).base
def signatures (h : Header) (m : Arm64.Memory) : Signatures := (List.range h.count).map (h.signatureAt m)

variable {h : Header} {m n : Arm64.Memory}

theorem Valid.slot_fits (v : h.Valid) (i) (lt : i < h.count) : h.offset + 96 * i + 96 ≤ h.region.bytes := by
  change _ ≤ h.size
  have := v.fits
  omega

theorem Valid.slot_valid (v : h.Valid) (i) (lt : i < h.count) : (h.slot i).Valid :=
  regionSlice_valid _ _ _ v.valid (v.slot_fits i lt)

theorem Valid.slot_inside (v : h.Valid) (i) (lt : i < h.count) :
    ∀ p, (h.slot i).Contains p → h.region.Contains p :=
  regionSlice_inside _ _ _ v.valid (v.slot_fits i lt)

theorem slot_succ (h : Header) (i : Nat) : (h.slot (i+1)).base = (h.slot i).base + 96#64 := by
  simp only [slot,regionSlice,Nat.mul_add,Nat.mul_one,← Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc]

theorem Valid.aligned (v : h.Valid) (i : Nat) : (h.slot i).base.toNat % 8 = 0 := by
  change (h.base + BitVec.ofNat 64 (h.offset + 96 * i)).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,v.baseAligned,
    BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod h.offset (96 * i) 8,v.offsetAligned]
  omega

theorem Valid.word (v : h.Valid) (same : ∀ p, h.region.Contains p → m.cells p = n.cells p)
    (i : Nat) (bound : i + 8 ≤ 24) :
    m.read64 (h.base + BitVec.ofNat 64 i) = n.read64 (h.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset _ v.valid _ (by
    change _ < h.size
    have := v.fits;have := v.afterHeader;omega))

theorem Valid.read_eq (v : h.Valid) (same : ∀ p, h.region.Contains p → m.cells p = n.cells p) :
    read m h.base = read n h.base := by
  have z := v.word same 0 (by decide)
  simp only [BitVec.add_zero] at z
  rw [read,read,z,v.word same 8 (by decide),v.word same 16 (by decide)]

theorem Valid.signatures_eq (v : h.Valid) (same : ∀ p, h.region.Contains p → m.cells p = n.cells p) :
    h.signatures m = h.signatures n := by
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  apply Vector.ext
  intro j bound
  have hit := caller_region_contains_offset _ (v.slot_valid i lt) j bound
  have eq := same _ (v.slot_inside i lt _ hit)
  simp only [signatureAt,readMemoryBytes,Vector.getElem_ofFn,Arm64.Memory.read8,eq]

theorem count_eq (h : Header) (m : Arm64.Memory) : (h.signatures m).length = h.count := by simp [signatures]

theorem offset_eq (m : Arm64.Memory) (p : Address) :
    m.read64 (p+8#64) = BitVec.ofNat 64 (read m p).offset := by simp [read]

theorem remaining_eq (m : Arm64.Memory) (p : Address) :
    m.read64 (p+16#64) = BitVec.ofNat 64 (read m p).count := by simp [read]

theorem is_empty (m : Arm64.Memory) (p : Address) :
    m.read64 (p+16#64) = 0#64 ↔ (read m p).count = 0 := by
  change _ ↔ (m.read64 _).toNat = 0
  bv_omega

def remaining (h : Header) (i : Nat) := BitVec.ofNat 64 (h.count - i)
theorem remaining_zero (h : Header) : h.remaining 0 = BitVec.ofNat 64 h.count := by simp [remaining]

theorem remaining_succ (h : Header) {i} (hi : i < h.count) :
    h.remaining i - 1#64 = h.remaining (i+1) := by
  unfold remaining
  conv => lhs; rw [show h.count - i = (h.count - (i+1)) + 1 by omega,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem Valid.finished (v : h.Valid) (i : Nat) :
    h.remaining i = 0#64 ↔ h.count ≤ i := by
  have b := v.valid
  change h.base.toNat + h.size ≤ 2^64 at b
  have l := v.fits
  have n : h.count - i < 2^64 := by omega
  rw [remaining,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt n]
  change _ = 0 ↔ _
  omega

end Header

#print axioms Header.Valid.slot_fits
#print axioms Header.Valid.slot_valid
#print axioms Header.Valid.slot_inside
#print axioms Header.slot_succ
#print axioms Header.Valid.aligned
#print axioms Header.Valid.word
#print axioms Header.Valid.read_eq
#print axioms Header.Valid.signatures_eq
#print axioms Header.count_eq
#print axioms Header.offset_eq
#print axioms Header.remaining_eq
#print axioms Header.is_empty
#print axioms Header.remaining_zero
#print axioms Header.remaining_succ
#print axioms Header.Valid.finished

end Crypto.BlsAggregate
