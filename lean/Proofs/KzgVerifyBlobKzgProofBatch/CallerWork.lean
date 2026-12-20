import Proofs.KzgVerifyBlobKzgProofBatch.CallerEffect

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_subset regionSlice_valid)
open Crypto.Kzg.BatchImages.Workspace (slot Usable)

variable {k : Stack} {l : Layout} {v : Input} {m n : Arm64.Memory} {r : BlobRow}
  {depth : Nat}

theorem tempOutside (valid : r.Valid) (m : Arm64.Memory) (size q : Address)
    (miss : ¬r.temp.Contains q) : (m.write64 r.temp.base size).cells q = m.cells q := by
  have ok : r.temp.Valid := valid.work.1.valid
  have length : r.temp.bytes = 393216 := rfl
  have short : (⟨r.temp.base,8⟩ : Region).Valid := by
    unfold Region.Valid at ok ⊢
    simp only
    omega
  apply BlsPairingCheck.outside_store _ _ short
  intro hit
  apply miss
  unfold Region.Contains at *
  simp only at hit
  omega

theorem usableIn {s : Region} {off len : Nat} (v : s.Valid)
    (_h : Usable s off len) (fits : 8 + off + len ≤ s.bytes) :
    Within (slot s off len) (slot s 0 (s.bytes - 8)) := by
  exact regionSlice_subset _ _ _ _ _ v (by omega) (by omega) (by omega)

theorem Space.work (h : Space l v k) (valid : r.Valid) (scratch : r.scratch = l.scratch v)
    (fits : depth ≤ k.depth)
    (writes : ∀ q, ¬(stackRegion k.child depth).Contains q → ¬k.returnSlot.Contains q →
      ¬r.temp.Contains q → ¬r.z.Contains q → ¬r.y.Contains q → n.cells q = m.cells q) :
    Effect l v k m n := by
  have ready := valid.ready
  have total := ready.space
  have lt := valid.range
  have work := ready.usable 0 (r.scratch.bytes - 8) (by decide) (by omega)
  have tmp : Within r.temp (BatchImages.Workspace.slot r.scratch 0 (r.scratch.bytes - 8)) :=
    usableIn ready.valid valid.work.1 (by omega)
  have z : Within r.z (BatchImages.Workspace.slot r.scratch 0 (r.scratch.bytes - 8)) :=
    usableIn ready.valid valid.work.2.1 (by omega)
  have y : Within r.y (BatchImages.Workspace.slot r.scratch 0 (r.scratch.bytes - 8)) :=
    usableIn ready.valid valid.work.2.2.1 (by omega)
  rw [scratch] at work tmp z y
  apply h.slot fits work
  exact fun q stack ret miss =>
    writes q stack ret (mt (tmp q) miss) (mt (z q) miss) (mt (y q) miss)

#print axioms tempOutside
#print axioms usableIn
#print axioms Space.work
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
