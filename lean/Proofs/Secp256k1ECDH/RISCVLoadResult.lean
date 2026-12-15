import Proofs.Secp256k1ECDH.RISCVEntryGrants
import Proofs.Secp256k1ECDH.RISCVRejected
import Proofs.Secp256k1ECDH.RISCVLoadResources
import Proofs.Secp256k1Decompress.PointView

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)


open Crypto.Secp256k1.Decompress (input_equal PointView point_view)
def savedIntact (s u : CPU) : Prop :=
  ∀ p, (regionSlice (stackBuffer s) 1280 104).Contains p → u.mem.cells p = (saved s).mem.cells p

theorem start_kept {base : BitVec 64} {s u : CPU}
    (h : Initial base s) (e : LoadStarted base s u) :
    sameOutside s u ∧ savedIntact s u := by
  constructor
  · intro p away
    rw [e.mem]
    exact saved_outside h p away
  · intro p _
    rw [e.mem]

theorem LiftRequirements.input_eq {base : BitVec 64} {s : CPU} (c : LiftRequirements base s) (h : Initial base s) :
    LiftX.RISCV64.inputBytes (loadStart s) = initialKey s := by
  unfold LiftX.RISCV64.inputBytes initialKey
  rw [(load_started h).lift_geometry.2.1]
  exact input_equal c.input.extent rfl
    (fun p inside => (start_kept h (load_started h)).1 p (fun bad => c.stackInput p ⟨bad,inside⟩))

def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ PointView m p r

def liftValue (s t : CPU) : Prop :=
  decodedValue (LiftX.lift (initialKey s)) (t.reg 10) t.mem (projective s).base

structure AfterLift (base : BitVec 64) (s t : CPU) : Prop where
  pc : t.pc = base + 42#64
  stack : t.reg 2 = s.reg 2 - 400#64
  input : t.reg 9 = s.reg 11
  output : t.reg 18 = s.reg 12
  frame : sameOutside s t
  spills : savedIntact s t
  value : liftValue s t

attribute [local irreducible] liftValue LiftX.lift initialKey LiftX.RISCV64.inputBytes LiftX.pointBytes loadStart LiftX.RISCV64.outputBuffer PointAdd.encode

set_option maxHeartbeats 460000 in
private theorem decode_result (v : CPU) (code : BitVec 64) (m : Arm64.Memory)
    (val : LiftX.RISCV64.agrees v code m) :
    decodedValue (LiftX.lift (LiftX.RISCV64.inputBytes v)) code m (LiftX.RISCV64.outputBuffer v).base := by
  have bridge (q : Option PointMul.Point)
      (eq : LiftX.reference (LiftX.RISCV64.inputBytes v) = q.map PointAdd.encode) :
      decodedValue q code m (LiftX.RISCV64.outputBuffer v).base := by
    unfold LiftX.RISCV64.agrees at val
    rw [eq] at val
    cases q with
    | none => exact val
    | some r =>
      change code = 0#64 ∧ LiftX.pointBytes m (LiftX.RISCV64.outputBuffer v).base = PointAdd.encode r at val
      exact And.intro val.1 (point_view val.2)
  exact bridge _ rfl

attribute [local irreducible] decodedValue

theorem LiftRequirements.lift_result {base : BitVec 64} {s : CPU} (c : LiftRequirements base s) (h : Initial base s) {u t : CPU}
    (res : LiftX.RISCV64.Result (liftBase base) (loadStart s) u)
    (ret : LiftX.RISCV64.Returned (loadStart s) u t) :
    AfterLift base s t := by
  have entry := load_started h
  obtain ⟨away,save⟩ := start_kept h entry
  obtain ⟨fr,_,dst⟩ := entry.lift_geometry
  have kept (p : BitVec 64) (h : ¬(regionSlice (stackBuffer s) 448 544).Contains p)
      (d : ¬(projective s).Contains p) :
      t.mem.cells p = (loadStart s).mem.cells p := by
    rw [ret.memory]
    apply res.frame.unchanged
    · change ¬(LiftX.RISCV64.stackBuffer (loadStart s)).Contains p
      rw [fr]; exact h
    · change ¬(LiftX.RISCV64.outputBuffer (loadStart s)).Contains p
      rw [dst]; exact d
  refine ⟨ret.pc.trans entry.link,?_,(ret.restored 2).trans entry.input,(ret.restored 3).trans entry.output,?_,?_,?_⟩
  · exact ret.stack.trans entry.sp
  · intro p outside
    apply Eq.trans _ (away p outside)
    exact kept p (mt (regionSlice_inside _ 448 544 c.stackRead.extent (by change 448 + 544 ≤ 1392; decide) p) outside)
      (mt (regionSlice_inside _ 1024 96 c.stackRead.extent (by change 1024 + 96 ≤ 1392; decide) p) outside)
  · intro p inside
    have fit : 1280 + 104 ≤ (stackBuffer s).bytes := by change 1384 ≤ 1392; decide
    apply Eq.trans _ (save p inside)
    exact kept p (fun bad => regionSlices_disjoint _ 448 544 1280 104 c.stackRead.extent (by decide) fit p ⟨bad,inside⟩)
      (fun bad => regionSlices_disjoint _ 1024 96 1280 104 c.stackRead.extent (by decide) fit p ⟨bad,inside⟩)
  · have v := decode_result _ _ _ res.value
    rw [c.input_eq h,dst] at v
    simp only [liftValue,ret.status,ret.memory]
    exact v

def LiftRun (base : BitVec 64) (s : CPU) (events : List (List Crypto.RISCV64.Access)) : Prop :=
  ∃ u tr, Replay (LiftX.RISCV64.imagesAt (liftBase base)) (loadStart s) tr u ∧
    LiftX.RISCV64.Observed (liftBase base) (loadStart s) tr ∧
    LiftX.RISCV64.Result (liftBase base) (loadStart s) u ∧
    events = tr ++ LiftX.RISCV64.leaveTrace u

theorem LiftRequirements.run_lift {base : BitVec 64} {s : CPU} (c : LiftRequirements base s) (h : Initial base s) :
    ∃ t events, Replay (imagesAt base) (loadStart s) events t ∧
      LiftRun base s events ∧ AfterLift base s t := by
  have e := load_started h
  have k := c.lift_child (start_replay h) e (start_kept h e).1
  obtain ⟨u,events,path,obs,r⟩ := k.body
  obtain ⟨last,ret⟩ := k.exit_path path r
  exact ⟨_,_,embed_lift (path.append last),⟨u,events,path,obs,r,rfl⟩,c.lift_result h r ret⟩

end Crypto.Secp256k1.ECDH.RISCV64
