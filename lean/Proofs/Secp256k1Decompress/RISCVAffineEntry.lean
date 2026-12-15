import Proofs.Secp256k1Decompress.RISCVGate
import Proofs.Secp256k1PointAffine.RISCVWrapperTrace

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 550000

open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)

def affineEntry (t : CPU) := Child.affine.entered t

def affineEvents (t : CPU) := blockTrace Child.affine.ops t

theorem Invocation.affine_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr} {q : PointMul.Point}
    (path : Replay (imagesAt base) s tr u) (r : Tested base s u) (ok : LiftX.lift (inputBytes s) = some q) :
    Replay (imagesAt base) u (affineEvents u) (affineEntry u) := by
  exact Child.affine.replay c path (r.accept ok).1

attribute [local irreducible] LiftX.lift inputBytes

theorem Invocation.affine_ready {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {q : PointMul.Point}
    (r : Tested base s u) (ok : LiftX.lift (inputBytes s) = some q) :
    Ready true base s (affineEntry u) ∧ savedIntact s (affineEntry u) ∧
    PointView (affineEntry u).mem (projective s).base q := by
  obtain ⟨pc,view⟩ := r.accept ok
  have e := Child.affine.entry (base := base) (s := u) pc
  have same (p : BitVec 64) :
      (affineEntry u).mem.cells p = u.mem.cells p := by
    unfold affineEntry
    rw [e.memory]
  refine ⟨⟨e.pc,?_,e.first.trans r.stack,?_,e.destination.trans r.destination,e.link,?_⟩,?_,?_⟩
  · exact e.stack.trans r.stack
  · refine e.result.trans ?_
    change u.reg 2 + 96#64 = (coordinatesArea s).base
    rw [r.stack]
    unfold localsArea coordinatesArea regionSlice
    rw [BitVec.add_assoc]; rfl
  · intro p outside
    exact (same p).trans (r.frame p outside)
  · intro p h
    exact (same p).trans (r.saved p h)
  · unfold affineEntry; rw [e.memory]; exact view

theorem Invocation.affine_invocation {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr} {q : PointMul.Point}
    (path : Replay (imagesAt base) s tr u) (r : Tested base s u) (ok : LiftX.lift (inputBytes s) = some q) :
    PointAffine.RISCV64.Invocation (affineBase base) (affineEntry u) := by
  obtain ⟨e,_,view⟩ := c.affine_ready r ok
  apply c.affine_child (path.append (c.affine_path path r ok)) e
  intro i

  have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases split with h|h|h <;> subst i
  · change (Crypto.P256.ModAdd.ARM64.readLimbs (affineEntry u).mem ((projective s).base + 0#64)).value < _
    rw [BitVec.add_zero,view.x]; exact q.x.lt
  · exact view.y.symm ▸ q.y.lt
  · exact view.z.symm ▸ q.z.lt

end Crypto.Secp256k1.Decompress.RISCV64
