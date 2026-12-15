import Proofs.Secp256k1Decompress.X86Gate
import Proofs.Secp256k1PointAffine.X86WrapperTrace

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 550000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)

def affineEntry (t : Cpu) := Child.affine.entered t

def affineEvents (t : Cpu) := Child.affine.events t

theorem Invocation.affine_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr} {q : PointMul.Point}
    (path : LinkedReplay (family base) a s tr u) (r : Tested base s u) (ok : LiftX.lift (inputBytes s) = some q) :
    LinkedReplay (family base) a u (affineEvents u) (affineEntry u) := by
  have access := c.access .main
  exact Child.affine.replay (r.accept ok).1 r.live
    (path.keeps_code access (c.code .main)) ⟨access.code,access.separate⟩ (c.slot_access r.stack)

attribute [local irreducible] LiftX.lift inputBytes

theorem Invocation.affine_ready {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {q : PointMul.Point}
    (r : Tested base s u) (ok : LiftX.lift (inputBytes s) = some q) :
    Ready true base s (affineEntry u) ∧ savedIntact s (affineEntry u) ∧
    PointView (byteView (affineEntry u).mem) (projective s).base q := by
  obtain ⟨pc,view⟩ := r.accept ok
  have e := Child.affine.entry (base := base) (s := u) pc r.live c.affineCanonical
  have same (p : BitVec 64) (away : ¬(returnSlot s).Contains p) :
      (byteView (affineEntry u).mem).cells p = (byteView u.mem).cells p := by
    unfold affineEntry
    rw [c.push_outside .affine e r.stack p away]
  refine ⟨⟨e.pc,?_,e.first.trans r.stack,?_,e.destination.trans r.destination,e.link,?_,e.live⟩,?_,?_⟩
  · unfold affineEntry; rw [e.stack,r.stack]
  · refine e.result.trans ?_
    change u.regs.get .rsp + 96#64 = (coordinatesArea s).base
    rw [r.stack]
    unfold localsArea coordinatesArea regionSlice
    rw [BitVec.add_assoc]; rfl
  · intro p outside
    exact (same p (mt (c.slot_inside p) outside)).trans (r.frame p outside)
  · intro p h
    exact (same p (fun bad => c.slot_saved p ⟨bad,h⟩)).trans (r.saved p h)
  · have valid : (projective s).Valid := regionSlice_valid _ _ _ c.stackRead.extent (by change 472 + 96 ≤ 688; decide)
    have split : (returnSlot s).Disjoint (projective s) :=
      regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by decide) (by change 472 + 96 ≤ 688; decide)
    have words := read_limbs_on valid (fun p inside => same p (fun bad => split p ⟨bad,inside⟩))
    have first := words 0 (by change 32 ≤ 96; decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at first
    exact ⟨(congrArg Crypto.P256.ModAdd.Words.value first).trans view.x,
      (congrArg Crypto.P256.ModAdd.Words.value (words 32 (by change 64 ≤ 96; decide))).trans view.y,
      (congrArg Crypto.P256.ModAdd.Words.value (words 64 (by change 96 ≤ 96; decide))).trans view.z⟩

theorem Invocation.affine_invocation {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr} {q : PointMul.Point}
    (path : LinkedReplay (family base) a s tr u) (r : Tested base s u) (ok : LiftX.lift (inputBytes s) = some q) :
    PointAffine.X86_64.Invocation (affineBase base) a (affineEntry u) := by
  obtain ⟨e,_,view⟩ := c.affine_ready r ok
  apply c.affine_child (path.append (c.affine_path path r ok)) e
  intro i
  rw [read_view]
  have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases split with h|h|h <;> subst i
  · change (Crypto.P256.ModAdd.ARM64.readLimbs (byteView (affineEntry u).mem) ((projective s).base + 0#64)).value < _
    rw [BitVec.add_zero,view.x]; exact q.x.lt
  · exact view.y.symm ▸ q.y.lt
  · exact view.z.symm ▸ q.z.lt

end Crypto.Secp256k1.Decompress.X86_64
