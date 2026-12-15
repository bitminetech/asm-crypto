import Proofs.Secp256k1ECDH.ARMLoadResources
import Proofs.Secp256k1Decompress.PointView

namespace Crypto.Secp256k1.ECDH.ARM64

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


open Crypto.Secp256k1.Decompress (input_equal PointView point_view)
def savedIntact (s u : State) : Prop :=
  ∀ p, (regionSlice (stackBuffer s) 1216 96).Contains p → u.mem.cells p = (framed s).mem.cells p

theorem start_kept {base : BitVec 64} {s u : State}
    (h : Initial base s) (e : LoadStarted base s u) :
    sameOutside s u ∧ savedIntact s u := by
  constructor
  · intro p away
    rw [e.memory]
    exact framed_outside h p away
  · intro p _
    rw [e.memory]

theorem LiftRequirements.input_eq {base : BitVec 64} {s : State} (c : LiftRequirements base s) (h : Initial base s) :
    LiftX.ARM64.inputBytes (loadStart s) = initialKey s := by
  unfold LiftX.ARM64.inputBytes initialKey
  rw [(load_started h).lift_geometry.2.1]
  exact input_equal c.input.valid rfl
    (fun p inside => (start_kept h (load_started h)).1 p (fun bad => c.stackInput p ⟨bad,inside⟩))

def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ PointView m p r

def liftValue (s t : State) : Prop :=
  decodedValue (LiftX.lift (initialKey s)) (t.readReg64 .x0) t.mem (projective s).base

structure AfterLift (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 56#64
  stack : t.sp = s.sp - 384#64
  input : t.readReg64 .x19 = s.readReg64 .x1
  output : t.readReg64 .x20 = s.readReg64 .x2
  frame : sameOutside s t
  spills : savedIntact s t
  value : liftValue s t
  live : t.status = .Running

attribute [local irreducible] liftValue LiftX.lift initialKey LiftX.ARM64.inputBytes LiftX.pointBytes loadStart LiftX.ARM64.outputBuffer PointAdd.encode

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

theorem LiftRequirements.lift_result {base : BitVec 64} {s : State} (c : LiftRequirements base s) (h : Initial base s) {u t : State}
    (res : LiftX.ARM64.Result (liftBase base) (loadStart s) u)
    (ret : LiftX.ARM64.Returned (loadStart s) u t) :
    AfterLift base s t := by
  have entry := load_started h
  obtain ⟨away,save⟩ := start_kept h entry
  obtain ⟨fr,_,dst⟩ := entry.lift_geometry
  have kept (p : BitVec 64) (h : ¬(regionSlice (stackBuffer s) 448 480).Contains p)
      (d : ¬(projective s).Contains p) :
      t.mem.cells p = (loadStart s).mem.cells p := by
    rw [ret.memory]
    apply res.frame.unchanged
    · change ¬(LiftX.ARM64.stackBuffer (loadStart s)).Contains p
      rw [fr]; exact h
    · change ¬(LiftX.ARM64.outputBuffer (loadStart s)).Contains p
      rw [dst]; exact d
  refine ⟨ret.pc.trans entry.link,?_,(ret.saved 2).trans entry.input,(ret.saved 3).trans entry.output,?_,?_,?_,ret.live⟩
  · exact ret.stack.trans entry.stack
  · intro p outside
    apply Eq.trans _ (away p outside)
    exact kept p (mt (regionSlice_inside _ 448 480 c.stackRead.valid (by change 448 + 480 ≤ 1312; decide) p) outside)
      (mt (regionSlice_inside _ 960 96 c.stackRead.valid (by change 960 + 96 ≤ 1312; decide) p) outside)
  · intro p inside
    have fit : 1216 + 96 ≤ (stackBuffer s).bytes := by change 1312 ≤ 1312; decide
    apply Eq.trans _ (save p inside)
    exact kept p (fun bad => regionSlices_disjoint _ 448 480 1216 96 c.stackRead.valid (by decide) fit p ⟨bad,inside⟩)
      (fun bad => regionSlices_disjoint _ 960 96 1216 96 c.stackRead.valid (by decide) fit p ⟨bad,inside⟩)
  · have v := decode_result _ _ _ res.value
    rw [c.input_eq h,dst] at v
    simp only [liftValue,ret.status,ret.memory]
    exact v

def LiftRun (base : BitVec 64) (s : State) (events : List Crypto.ARM64.Imported.InstructionObservation) : Prop :=
  ∃ u tr, LinkedExecution (LiftX.ARM64.imageAt (liftBase base)) (loadStart s) tr u ∧
    LiftX.ARM64.Observed (liftBase base) (loadStart s) tr ∧
    LiftX.ARM64.Result (liftBase base) (loadStart s) u ∧
    events = tr ++ LiftX.ARM64.leaveTrace u

theorem LiftRequirements.run_lift {base : BitVec 64} {s : State} (c : LiftRequirements base s) (h : Initial base s) :
    ∃ t events, LinkedExecution (imagesAt base) (loadStart s) events t ∧
      LiftRun base s events ∧ AfterLift base s t := by
  have e := load_started h
  have k := c.lift_child (start_replay h) e (start_kept h e).1
  obtain ⟨u,events,path,obs,r⟩ := k.body
  obtain ⟨last,ret⟩ := k.exit_path path r
  exact ⟨_,_,embed_lift (path.append last),⟨u,events,path,obs,r,rfl⟩,c.lift_result h r ret⟩

end Crypto.Secp256k1.ECDH.ARM64
