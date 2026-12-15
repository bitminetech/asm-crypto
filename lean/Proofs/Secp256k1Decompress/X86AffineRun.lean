import Proofs.Secp256k1PointAffine.X86TraceBound
import Proofs.Secp256k1Decompress.X86AffineEntry

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)

open Crypto.Secp256k1.PointAdd (Montgomery)
open EthLib.Cryptography.Word64 (rawOfNat_val)

theorem affine_reference {base : BitVec 64} {a : Authority} {s : Cpu} {p : PointMul.Point}
    (c : PointAffine.X86_64.Invocation base a s)
    (raw : PointView (byteView s.mem) (PointAffine.X86_64.inputBuffer s).base p) :
    PointAffine.reference c.inputPoint = coordinates p := by
  have x : PointAffine.X86_64.inputValue s 0 = p.x.raw.val := by
    unfold PointAffine.X86_64.inputValue
    change (readLimbs s.mem ((PointAffine.X86_64.inputBuffer s).base + 0#64)).value = _
    rw [BitVec.add_zero,read_view]
    exact raw.x
  have y : PointAffine.X86_64.inputValue s 1 = p.y.raw.val := by
    unfold PointAffine.X86_64.inputValue
    rw [read_view]
    exact raw.y
  have z : PointAffine.X86_64.inputValue s 2 = p.z.raw.val := by
    unfold PointAffine.X86_64.inputValue
    rw [read_view]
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

structure Converted (base : BitVec 64) (s t : Cpu) (xy : Nat × Nat) : Prop where
  pc : t.rip = base + 56#64
  stack : t.regs.get .rsp = (localsArea s).base
  destination : t.regs.get .rbp = (outputBuffer s).base
  frame : sameOutside s t
  saved : savedIntact s t
  x : (readLimbs t.mem ((localsArea s).base + 96#64)).value = xy.1
  y : (readLimbs t.mem ((localsArea s).base + 128#64)).value = xy.2
  live : t.ms = none

theorem Invocation.converted {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u t : Cpu} {q : PointMul.Point}
    (r : Tested base s u) (ok : LiftX.lift (inputBytes s) = some q)
    (child : PointAffine.X86_64.Invocation (affineBase base) a (affineEntry u))
    (res : PointAffine.X86_64.Result (affineEntry u) t child.inputPoint) :
    Converted base s t (coordinates q) := by
  obtain ⟨entry,save,view⟩ := c.affine_ready r ok
  obtain ⟨fr,src,dst,_⟩ := entry.affine_geometry
  have value := res.output.trans (affine_reference child (p := q) (by rw [src]; exact view))
  have addr : (coordinatesArea s).base = (localsArea s).base + 96#64 := by
    unfold coordinatesArea localsArea regionSlice
    rw [BitVec.add_assoc]; rfl
  unfold PointAffine.X86_64.readPair at value
  rw [dst,addr,BitVec.add_assoc] at value
  have kept (p : BitVec 64) (h : ¬(regionSlice (stackBuffer s) 128 336).Contains p)
      (d : ¬(coordinatesArea s).Contains p) :
      (byteView t.mem).cells p = (byteView (affineEntry u).mem).cells p := by
    apply Crypto.P256.PointLoad.X86_64.view_cells
    apply res.outside
    · rw [fr]; exact h
    · rw [dst]; exact d
  refine ⟨res.returns.trans entry.link,?_,(res.registers 1).trans entry.destination,
    ?_,?_,congrArg Prod.fst value,congrArg Prod.snd value,res.live⟩
  · rw [res.stack,entry.stack,BitVec.sub_add_cancel]
  · intro p outside
    apply Eq.trans _ (entry.frame p outside)
    exact kept p (mt (regionSlice_inside _ 128 336 c.stackRead.extent (by change 464 ≤ 688; decide) p) outside)
      (mt (regionSlice_inside _ 568 64 c.stackRead.extent (by change 568 + 64 ≤ 688; decide) p) outside)
  · intro p inside
    have fit : 640 + 48 ≤ (stackBuffer s).bytes := Nat.le_refl 688
    apply Eq.trans _ (save p inside)
    exact kept p (fun bad => regionSlices_disjoint _ 128 336 640 48 c.stackRead.extent (by decide) fit p ⟨bad,inside⟩)
      (fun bad => regionSlices_disjoint _ 568 64 640 48 c.stackRead.extent (by decide) fit p ⟨bad,inside⟩)

def affineBound := PointAffine.X86_64.stepBound

theorem Invocation.convert {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr} {q : PointMul.Point}
    (path : LinkedReplay (family base) a s tr u) (r : Tested base s u) (ok : LiftX.lift (inputBytes s) = some q) :
    ∃ t events, LinkedReplay (family base) a u (affineEvents u ++ events) t ∧
      Converted base s t (coordinates q) ∧ events.length ≤ affineBound := by
  have child := c.affine_invocation path r ok
  obtain ⟨powered,invocation,run,result,_⟩ := child.execute
  exact ⟨_,_,(c.affine_path path r ok).append (embed_affine run),c.converted r ok child result,
    PointAffine.X86_64.transcript_bound _ _ invocation⟩

end Crypto.Secp256k1.Decompress.X86_64
