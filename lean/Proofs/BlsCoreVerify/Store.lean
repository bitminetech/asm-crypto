import Proofs.BlsCoreVerify.Slots
import Proofs.BlsG2Uncompress.Curve

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsCoreVerify

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Within Unchanged aligned_plus flip)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point (Input Retained Footprint)
open Crypto.HMACSHA256 (stackRegion)

variable {l : Layout} {k : Stack} {r s : Region} {m n u : Arm64.Memory}
  {msg : Input l.hash l.msg} {dst : Input l.hash DST} {depth : Nat}
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside copiedRegion copyWords copied_outside words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsPairingCheck (read_stored outside_store keep_word)
open Crypto.BlsSkToPk (install Literals)
open EthLib.Cryptography.Bls (G1 G2)
variable {p xy one : Word}

theorem keep_g1 (v : (BlsG1Double.pointRegion p).Valid) (h : Unchanged m n (BlsG1Double.pointRegion p)) :
    BlsG1Double.readPoint n p = BlsG1Double.readPoint m p := by
  have left (i : Nat) (hi : i + 48 ≤ 144) :
      readWords n (p + BitVec.ofNat 64 i) = readWords m (p + BitVec.ofNat 64 i) :=
    words_agree n m (slice_valid ⟨p,144⟩ i 48 v hi (by decide))
      (h.sub (slice_inside ⟨p,144⟩ i 48 v hi (by decide)))
  have lo := left 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at lo
  simp only [BlsG1Double.readPoint,lo,left 48 (by decide),left 96 (by decide)]

theorem keep_g2 (v : (BlsG2Double.pointRegion p).Valid) (h : Unchanged m n (BlsG2Double.pointRegion p)) :
    BlsG2Double.readPoint n p = BlsG2Double.readPoint m p := by
  have right (i : Nat) (hi : i + 96 ≤ 288) :
      readFp2 n (p + BitVec.ofNat 64 i) = readFp2 m (p + BitVec.ofNat 64 i) :=
    fp2_bytes_agree n m (slice_valid ⟨p,288⟩ i 96 v hi (by decide))
      (h.sub (slice_inside ⟨p,288⟩ i 96 v hi (by decide)))
  have lo := right 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at lo
  simp only [BlsG2Double.readPoint,lo,right 96 (by decide),right 192 (by decide)]

theorem setup_outside (m : Arm64.Memory) (xy one : Word)
    (v : (BlsG1Double.pointRegion p).Valid) (a : Word) (away : ¬(BlsG1Double.pointRegion p).Contains a) :
    (install m p xy one).cells a = m.cells a := by
  have front : (copiedRegion p 12).Valid := by
    have t := slice_valid _ 0 96 v (by change _ ≤ 144; decide) (by decide)
    simpa [copiedRegion,slice,BlsG1Double.pointRegion] using t
  have back : (copiedRegion (p + 96#64) 6).Valid :=
    slice_valid _ 96 48 v (by change _ ≤ 144; decide) (by decide)
  unfold install
  rw [copied_outside _ _ _ _ back a (fun h => away
    (slice_inside _ 96 48 v (by change _ ≤ 144; decide) (by decide) a h))]
  apply copied_outside _ _ _ _ front
  intro hit
  apply away
  exact ⟨hit.1,lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 96 ≤ 144) _)⟩

def publish (l : Layout) (m : Arm64.Memory) (xy one : Word) :=
  (install m l.g xy one).write64 l.work.base 2

theorem publish_header (l : Layout) (m : Arm64.Memory) (xy one : Word) :
    (publish l m xy one).read64 l.work.base = 2 := read_stored _ _ _

theorem publish_generator (v : l.Valid) (lit : Literals m xy one)
    (z : (BlsFp2Mul.fieldRegion one).Valid) (sep : l.work.Disjoint (BlsFp2Mul.fieldRegion one)) :
    BlsG1Double.readPoint (publish l m xy one) l.g = BlsCoreVerifyPoint.encode G1.generator := by
  have far := v.distinct (by decide : Slot.header ≠ Slot.generator)
  rw [l.header] at far
  refine (keep_g1 (p := l.g) (m := install m l.g xy one) (v.slot .generator) ?_).trans
    (generator (v.slot .generator) z (fun a h => sep a ⟨v.inside .generator a h.1,h.2⟩) lit)
  exact fun a h => outside_store _ _ v.header_valid a (fun i => far a ⟨i,h⟩)

theorem publish_unchanged (v : l.Valid) (m : Arm64.Memory) (xy one : Word)
    (hh : (l.slot .header).Disjoint r) (hg : (l.slot .generator).Disjoint r) :
    Unchanged m (publish l m xy one) r := by
  rw [l.header] at hh
  intro a hit
  exact (outside_store _ _ v.header_valid a (fun i => hh a ⟨i,hit⟩)).trans
    (setup_outside m xy one (p := l.g) (v.slot .generator) a (fun i => hg a ⟨i,hit⟩))

theorem publish_keeps (v : l.Valid) (m : Arm64.Memory) (xy one : Word) {a : Slot}
    (hh : Slot.header ≠ a) (hg : Slot.generator ≠ a) :
    Unchanged m (publish l m xy one) (l.slot a) :=
  publish_unchanged v m xy one (v.distinct hh) (v.distinct hg)

#print axioms keep_g1
#print axioms keep_g2
#print axioms setup_outside
#print axioms publish_header
#print axioms publish_generator
#print axioms publish_unchanged
#print axioms publish_keeps

end Crypto.BlsCoreVerify
