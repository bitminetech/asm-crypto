import Proofs.Secp256k1Decompress.RISCVLiftEntry
import Proofs.Secp256k1Decompress.PointView

namespace Crypto.Secp256k1.Decompress.RISCV64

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

theorem Invocation.input_eq {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    LiftX.RISCV64.inputBytes (liftedEntry s) = inputBytes s := by
  unfold LiftX.RISCV64.inputBytes inputBytes
  rw [c.lift_ready.1.lift_geometry.2.1]
  exact input_equal c.input.extent rfl
    (fun p h => c.lift_ready.1.frame p (fun bad => c.stackInput p ⟨bad,h⟩))

def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ PointView m p r

def liftValue (s t : CPU) : Prop :=
  decodedValue (LiftX.lift (inputBytes s)) (t.reg 10) t.mem (projective s).base

structure AfterLift (base : BitVec 64) (s t : CPU) : Prop where
  pc : t.pc = base + 40#64
  stack : t.reg 2 = (localsArea s).base
  destination : t.reg 18 = (outputBuffer s).base
  frame : sameOutside s t
  spills : savedIntact s t
  value : liftValue s t

attribute [local irreducible] liftValue LiftX.lift inputBytes LiftX.RISCV64.inputBytes LiftX.pointBytes liftedEntry LiftX.RISCV64.outputBuffer PointAdd.encode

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

theorem Invocation.lift_result {base : BitVec 64} {s : CPU} (c : Invocation base s) {u t : CPU}
    (res : LiftX.RISCV64.Result (liftBase base) (liftedEntry s) u)
    (ret : LiftX.RISCV64.Returned (liftedEntry s) u t) :
    AfterLift base s t := by
  obtain ⟨entry,save⟩ := c.lift_ready
  obtain ⟨fr,_,dst⟩ := entry.lift_geometry
  have kept (p : BitVec 64) (h : ¬(regionSlice (stackBuffer s) 0 544).Contains p)
      (d : ¬(projective s).Contains p) :
      t.mem.cells p = (liftedEntry s).mem.cells p := by
    rw [ret.memory]
    apply res.frame.unchanged
    · change ¬(LiftX.RISCV64.stackBuffer (liftedEntry s)).Contains p
      rw [fr]; exact h
    · change ¬(LiftX.RISCV64.outputBuffer (liftedEntry s)).Contains p
      rw [dst]; exact d
  refine ⟨ret.pc.trans entry.link,?_,(ret.restored 3).trans entry.destination,?_,?_,?_⟩
  · exact ret.stack.trans entry.stack
  · intro p outside
    apply Eq.trans _ (entry.frame p outside)
    exact kept p (mt (regionSlice_inside _ 0 544 c.stackRead.extent (by change 544 ≤ 816; decide) p) outside)
      (mt (regionSlice_inside _ 544 96 c.stackRead.extent (by change 544 + 96 ≤ 816; decide) p) outside)
  · intro p inside
    have fit : 704 + 112 ≤ (stackBuffer s).bytes := Nat.le_refl 816
    apply Eq.trans _ (save p inside)
    exact kept p (fun bad => regionSlices_disjoint _ 0 544 704 112 c.stackRead.extent (by decide) fit p ⟨bad,inside⟩)
      (fun bad => regionSlices_disjoint _ 544 96 704 112 c.stackRead.extent (by decide) fit p ⟨bad,inside⟩)
  · have v := decode_result _ _ _ res.value
    rw [c.input_eq,dst] at v
    simp only [liftValue,ret.status,ret.memory]
    exact v

def LiftRun (base : BitVec 64) (s : CPU) (events : List (List Crypto.RISCV64.Access)) : Prop :=
  ∃ u tr, Replay (LiftX.RISCV64.imagesAt (liftBase base)) (liftedEntry s) tr u ∧
    LiftX.RISCV64.Observed (liftBase base) (liftedEntry s) tr ∧
    LiftX.RISCV64.Result (liftBase base) (liftedEntry s) u ∧
    events = tr ++ LiftX.RISCV64.leaveTrace u

theorem Invocation.run_lift {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    ∃ t events, Replay (imagesAt base) s (liftEvents s ++ events) t ∧
      LiftRun base s events ∧ AfterLift base s t := by
  have k := c.lift_invocation
  obtain ⟨u,events,path,obs,r⟩ := k.body
  obtain ⟨last,ret⟩ := k.exit_path path r
  exact ⟨_,_,c.lift_path.append (embed_lift (path.append last)),⟨u,events,path,obs,r,rfl⟩,c.lift_result r ret⟩

end Crypto.Secp256k1.Decompress.RISCV64
