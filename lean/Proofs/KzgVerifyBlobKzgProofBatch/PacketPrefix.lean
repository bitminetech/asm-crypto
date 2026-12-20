import Proofs.KzgVerifyImpl.Stores
import Proofs.KzgVerifyBlobKzgProofBatch.NativePacket
import Proofs.KzgVerifyBlobKzgProofBatch.Addition

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Differences

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)
open Transcript (randomSlot randomValue Randomized Writes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

open EthLib.Cryptography.Bls (G1)
open Crypto.Kzg.G1Fft (HasPoint pointSlot same_point)
open Crypto.Kzg.BatchImages.Workspace (blobMsm blobData)
open Weights (Weighted Output Inputs Powers Header)

open Weights (nativeSum)
open Crypto.BlsG1Double (readPoint pointValue point_value decode_coordinates)
open Crypto.BlsFp12Conjugate (copyWords copied_outside)
open Crypto.BlsPairingCheck (read_stored outside_store)
open Crypto.Kzg.VerifyImpl (Holds)

variable {v : Input} {r : Region} {a : Batch} {m t : Arm64.Memory} {n cap x len : Nat}

def pairs (r : Region) := (slot r 524928 872).base

theorem addr (r : Region) (x len : Nat) :
    pairs r + BitVec.ofNat 64 x = (slot r (524928+x) len).base := by
  change r.base + BitVec.ofNat 64 (8+524928) + BitVec.ofNat 64 x =
    r.base + BitVec.ofNat 64 (8+(524928+x))
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]

def Leading (r : Region) (x : Nat) (m t : Arm64.Memory) :=
  ∀ y w, y % 8 = 0 → y+w ≤ x → ∀ q, (slot r y w).Contains q → t.cells q = m.cells q

theorem Leading.write (ready : Ready r cap n) (fits : 8+x+len ≤ r.bytes)
    (frame : ∀ q, r.Contains q → ¬(slot r x len).Contains q → t.cells q = m.cells q) :
    Leading r x m t := by
  intro y w align le q hit
  exact frame q ((ready.usable y w align (by omega)).inside q hit)
    (fun bad => ready.separate le fits q ⟨hit,bad⟩)

theorem Leading.all (ready : Ready r cap n) (fits : 8+x ≤ r.bytes)
    (frame : ∀ q, r.Contains q → t.cells q = m.cells q) : Leading r x m t :=
  fun y w align le q hit => frame q ((ready.usable y w align (by omega)).inside q hit)

theorem Leading.count (h : Leading r x m t) (ready : Ready r cap n) (le : 524936 ≤ x)
    (before : m.read64 (pairs r) = 2#64) : t.read64 (pairs r) = 2#64 := by
  have valid := (ready.usable 524928 8 (by decide) (by have := ready.space;omega)).valid
  have same := Crypto.Kzg.BatchInverse.load_same _ valid 0 (by change 0+8 ≤ 8;decide)
    (h 524928 8 (by decide) le)
  rw [BitVec.add_zero] at same
  exact same.trans before

theorem Leading.point (h : Leading r x m t) (ready : Ready r cap n)
    {y : Nat} (align : y % 8 = 0) (le : y+144 ≤ x) (fits : 8+x ≤ r.bytes)
    {p : Point} (before : HasPoint m (slot r y 144) p) : HasPoint t (slot r y 144) p :=
  before.move (same_point (ready.usable y 144 align (by omega)).valid rfl (h y 144 align le))

theorem Leading.holds (h : Leading r x m t) (ready : Ready r cap n)
    {y : Nat} (align : y % 8 = 0) (le : y+144 ≤ x) (fits : 8+x ≤ r.bytes)
    {p : Point} (before : Holds m (slot r y 144).base p) : Holds t (slot r y 144).base p := by
  have same := same_point (t := t) (m := m) (ready.usable y 144 align (by omega)).valid rfl
    (h y 144 align le)
  unfold Holds at *
  rw [point_value, same, ← point_value]
  exact before

theorem held {k : Region} {p : Point} (ok : HasPoint m k p) : Holds m k.base p := by
  unfold Holds
  rw [point_value,← decode_coordinates _ ok.canonical,ok.value]

theorem Sums.leading (h : Sums v r m a) (ready : Ready r v.capacity v.blobs.size)
    (frame : Leading r x m t) (le : 524784 ≤ x) (fits : 8+x ≤ r.bytes) : Sums v r t a :=
  ⟨h.checked,h.valid,
    frame.point ready (y := 524352) (by decide) (by omega) fits h.proofs,
    frame.point ready (y := 524496) (by decide) (by omega) fits h.products,
    frame.point ready (y := 524640) (by decide) (by omega) fits h.last⟩

structure Counted (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) : Prop extends Sums v r m a where
  count : m.read64 (pairs r) = 2#64

structure Copied (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) : Prop extends Counted v r m a where
  first : Holds m (slot r 524936 144).base (nativeSum .proofs a)

theorem Sums.store (h : Sums v r m a) (ready : Ready r v.capacity v.blobs.size)
    (eq : t = m.write64 (pairs r) 2#64) : Counted v r t a := by
  subst t
  have room := ready.space
  have ok := ready.usable 524928 8 (by decide) (by omega)
  exact ⟨h.leading ready (Leading.write (x := 524928) (len := 8) ready (by omega)
    (fun q _ => outside_store (a := pairs r) m 2#64 ok.valid q)) (by decide) (by omega),read_stored m (pairs r) 2#64⟩

theorem Counted.copy (h : Counted v r m a) (ready : Ready r v.capacity v.blobs.size)
    (eq : t = copyWords m (pairs r + 8#64) (slot r 524352 144).base 18) : Copied v r t a := by
  rw [addr r 8 144] at eq
  subst t
  have room := ready.space
  have ok := ready.usable 524936 144 (by decide) (by omega)
  have keep := Leading.write (x := 524936) (len := 144) (m := m) ready (by omega)
    (fun q _ => copied_outside m (slot r 524936 144).base (slot r 524352 144).base 18 ok.valid q)
  exact ⟨⟨h.toSums.leading ready keep (by decide) (by omega),keep.count ready le_rfl h.count⟩,
    (BlsG1AddAffine.copied_point m _ _).trans (held h.proofs)⟩

#print axioms addr
#print axioms Leading.write
#print axioms Leading.all
#print axioms Leading.count
#print axioms Leading.point
#print axioms Leading.holds
#print axioms held
#print axioms Sums.leading
#print axioms Sums.store
#print axioms Counted.copy

end Crypto.Kzg.VerifyBlobKzgProofBatch.Differences
