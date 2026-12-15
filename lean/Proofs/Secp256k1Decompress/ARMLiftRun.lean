import Proofs.Secp256k1Decompress.ARMLiftEntry
import Proofs.Secp256k1Decompress.PointView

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

theorem Invocation.input_eq {base : BitVec 64} {s : State} (c : Invocation base s) :
    LiftX.ARM64.inputBytes (liftedEntry s) = inputBytes s := by
  unfold LiftX.ARM64.inputBytes inputBytes
  rw [c.lift_ready.1.lift_geometry.2.1]
  exact input_equal c.input.valid rfl
    (fun p h => c.lift_ready.1.frame p (fun bad => c.stackInput p ⟨bad,h⟩))

def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ PointView m p r

def liftValue (s t : State) : Prop :=
  decodedValue (LiftX.lift (inputBytes s)) (t.readReg64 .x0) t.mem (projective s).base

structure AfterLift (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 52#64
  stack : t.sp = (localsArea s).base
  destination : t.readReg64 .x20 = (outputBuffer s).base
  frame : sameOutside s t
  spills : savedIntact s t
  value : liftValue s t
  live : t.status = .Running

attribute [local irreducible] liftValue LiftX.lift inputBytes LiftX.ARM64.inputBytes LiftX.pointBytes liftedEntry LiftX.ARM64.outputBuffer PointAdd.encode

set_option maxHeartbeats 460000 in
private theorem decode_result (v : State) (code : BitVec 64) (m : Arm64.Memory)
    (val : LiftX.ARM64.agrees v code m) :
    decodedValue (LiftX.lift (LiftX.ARM64.inputBytes v)) code m (LiftX.ARM64.outputBuffer v).base := by
  have bridge (q : Option PointMul.Point)
      (eq : LiftX.reference (LiftX.ARM64.inputBytes v) = q.map PointAdd.encode) :
      decodedValue q code m (LiftX.ARM64.outputBuffer v).base := by
    unfold LiftX.ARM64.agrees at val
    rw [eq] at val
    cases q with
    | none => exact val
    | some r =>
      change code = 0#64 ∧ LiftX.pointBytes m (LiftX.ARM64.outputBuffer v).base = PointAdd.encode r at val
      exact And.intro val.1 (point_view val.2)
  exact bridge _ rfl

attribute [local irreducible] decodedValue

theorem Invocation.lift_result {base : BitVec 64} {s : State} (c : Invocation base s) {u t : State}
    (res : LiftX.ARM64.Result (liftBase base) (liftedEntry s) u)
    (ret : LiftX.ARM64.Returned (liftedEntry s) u t) :
    AfterLift base s t := by
  obtain ⟨entry,save⟩ := c.lift_ready
  obtain ⟨fr,_,dst⟩ := entry.lift_geometry
  have kept (p : BitVec 64) (h : ¬(regionSlice (stackBuffer s) 0 480).Contains p)
      (d : ¬(projective s).Contains p) :
      t.mem.cells p = (liftedEntry s).mem.cells p := by
    rw [ret.memory]
    apply res.frame.unchanged
    · change ¬(LiftX.ARM64.stackBuffer (liftedEntry s)).Contains p
      rw [fr]; exact h
    · change ¬(LiftX.ARM64.outputBuffer (liftedEntry s)).Contains p
      rw [dst]; exact d
  refine ⟨ret.pc.trans entry.link,?_,(ret.saved 3).trans entry.destination,?_,?_,?_,ret.live⟩
  · exact ret.stack.trans entry.stack
  · intro p outside
    apply Eq.trans _ (entry.frame p outside)
    exact kept p (mt (regionSlice_inside _ 0 480 c.stackRead.valid (by change 480 ≤ 736; decide) p) outside)
      (mt (regionSlice_inside _ 480 96 c.stackRead.valid (by change 480 + 96 ≤ 736; decide) p) outside)
  · intro p inside
    have fit : 640 + 96 ≤ (stackBuffer s).bytes := Nat.le_refl 736
    apply Eq.trans _ (save p inside)
    exact kept p (fun bad => regionSlices_disjoint _ 0 480 640 96 c.stackRead.valid (by decide) fit p ⟨bad,inside⟩)
      (fun bad => regionSlices_disjoint _ 480 96 640 96 c.stackRead.valid (by decide) fit p ⟨bad,inside⟩)
  · have v := decode_result _ _ _ res.value
    rw [c.input_eq,dst] at v
    simp only [liftValue,ret.status,ret.memory]
    exact v

def LiftRun (base : BitVec 64) (s : State) (events : List Crypto.ARM64.Imported.InstructionObservation) : Prop :=
  ∃ u tr, LinkedExecution (LiftX.ARM64.imageAt (liftBase base)) (liftedEntry s) tr u ∧
    LiftX.ARM64.Observed (liftBase base) (liftedEntry s) tr ∧
    LiftX.ARM64.Result (liftBase base) (liftedEntry s) u ∧
    events = tr ++ LiftX.ARM64.leaveTrace u

theorem Invocation.run_lift {base : BitVec 64} {s : State} (c : Invocation base s) :
    ∃ t events, LinkedExecution (imagesAt base) s (liftEvents s ++ events) t ∧
      LiftRun base s events ∧ AfterLift base s t := by
  have k := c.lift_invocation
  obtain ⟨u,events,path,obs,r⟩ := k.body
  obtain ⟨last,ret⟩ := k.exit_path path r
  exact ⟨_,_,c.lift_path.append (embed_lift (path.append last)),⟨u,events,path,obs,r,rfl⟩,c.lift_result r ret⟩

end Crypto.Secp256k1.Decompress.ARM64
