import Proofs.Secp256k1Decompress.ARMAffineEntry

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

open Crypto.Secp256k1.PointAdd (Montgomery)
open EthLib.Cryptography.Word64 (rawOfNat_val)

theorem affine_reference {base : BitVec 64} {s : State} {p : PointMul.Point}
    (c : PointAffine.ARM64.Invocation base s)
    (raw : PointView s.mem (PointAffine.ARM64.inputBuffer s).base p) :
    PointAffine.reference c.inputPoint = coordinates p := by
  have x : PointAffine.ARM64.inputValue s 0 = p.x.raw.val := by
    unfold PointAffine.ARM64.inputValue
    change (readLimbs s.mem ((PointAffine.ARM64.inputBuffer s).base + 0#64)).value = _
    rw [BitVec.add_zero]
    exact raw.x
  have y : PointAffine.ARM64.inputValue s 1 = p.y.raw.val := by
    unfold PointAffine.ARM64.inputValue

    exact raw.y
  have z : PointAffine.ARM64.inputValue s 2 = p.z.raw.val := by
    unfold PointAffine.ARM64.inputValue

    exact raw.z
  have decode (n : Nat) (bound : n < PointAffine.prime) (v : Montgomery) (eq : n = v.raw.val) :
      PointAdd.field (PointAffine.ofResidue n bound) = PointAdd.field v := by
    apply Fin.ext
    change (EthLib.Cryptography.Word64.rawOfNat n).val = v.raw.val
    rw [rawOfNat_val n (bound.trans (by decide +kernel)), eq]
  have x' := decode _ (c.canonical 0) p.x x
  have y' := decode _ (c.canonical 1) p.y y
  have z' := decode _ (c.canonical 2) p.z z
  change ((PointAdd.field (PointAffine.ofResidue _ (c.canonical 0)) *
      EthLib.Cryptography.Fin.inverse (PointAdd.field (PointAffine.ofResidue _ (c.canonical 2)))).val,
    (PointAdd.field (PointAffine.ofResidue _ (c.canonical 1)) *
      EthLib.Cryptography.Fin.inverse (PointAdd.field (PointAffine.ofResidue _ (c.canonical 2)))).val) = _
  rw [x', y', z']
  rfl

structure Converted (base : BitVec 64) (s t : State) (xy : Nat × Nat) : Prop where
  pc : t.pc = base + 68#64
  stack : t.sp = (localsArea s).base
  destination : t.readReg64 .x20 = (outputBuffer s).base
  frame : sameOutside s t
  saved : savedIntact s t
  x : (readLimbs t.mem ((localsArea s).base + 96#64)).value = xy.1
  y : (readLimbs t.mem ((localsArea s).base + 128#64)).value = xy.2
  live : t.status = .Running

theorem Invocation.converted {base : BitVec 64} {s : State} (c : Invocation base s) {u t : State} {q : PointMul.Point}
    (r : Tested base s u) (ok : LiftX.lift (inputBytes s) = some q)
    (child : PointAffine.ARM64.Invocation (affineBase base) (affineEntry u))
    (res : PointAffine.ARM64.Result (affineEntry u) t child.inputPoint) :
    Converted base s t (coordinates q) := by
  obtain ⟨entry,save,view⟩ := c.affine_ready r ok
  obtain ⟨fr,src,dst⟩ := entry.affine_geometry
  have value := res.output.trans (affine_reference child (p := q) (by rw [src]; exact view))
  have addr : (coordinatesArea s).base = (localsArea s).base + 96#64 := by
    unfold coordinatesArea localsArea regionSlice
    rw [BitVec.add_assoc]; rfl
  unfold PointAffine.ARM64.readPair at value
  rw [dst,addr,BitVec.add_assoc] at value
  have kept (p : BitVec 64) (h : ¬(regionSlice (stackBuffer s) 144 336).Contains p)
      (d : ¬(coordinatesArea s).Contains p) :
      t.mem.cells p = (affineEntry u).mem.cells p := by

    apply res.outside
    · rw [fr]; exact h
    · rw [dst]; exact d
  refine ⟨res.returns.trans entry.link,?_,(res.registers 3).trans entry.destination,
    ?_,?_,congrArg Prod.fst value,congrArg Prod.snd value,res.live⟩
  · exact res.stack.trans entry.stack
  · intro p outside
    apply Eq.trans _ (entry.frame p outside)
    exact kept p (mt (regionSlice_inside _ 144 336 c.stackRead.valid (by change 480 ≤ 736; decide) p) outside)
      (mt (regionSlice_inside _ 576 64 c.stackRead.valid (by change 576 + 64 ≤ 736; decide) p) outside)
  · intro p inside
    have fit : 640 + 96 ≤ (stackBuffer s).bytes := Nat.le_refl 736
    apply Eq.trans _ (save p inside)
    exact kept p (fun bad => regionSlices_disjoint _ 144 336 640 96 c.stackRead.valid (by decide) fit p ⟨bad,inside⟩)
      (fun bad => regionSlices_disjoint _ 576 64 640 96 c.stackRead.valid (by decide) fit p ⟨bad,inside⟩)

def affineBound := 121067

theorem Invocation.convert {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr} {q : PointMul.Point}
    (path : LinkedExecution (imagesAt base) s tr u) (r : Tested base s u) (ok : LiftX.lift (inputBytes s) = some q) :
    ∃ t events, LinkedExecution (imagesAt base) u (affineEvents u ++ events) t ∧
      Converted base s t (coordinates q) ∧ events.length ≤ affineBound := by
  have child := c.affine_invocation path r ok
  obtain ⟨powered,invocation,run,result,_⟩ := child.execute
  exact ⟨_,_,(c.affine_path path r ok).append (embed_affine run),c.converted r ok child result,
    PointAffine.ARM64.transcript_bound _ _ invocation⟩

end Crypto.Secp256k1.Decompress.ARM64
