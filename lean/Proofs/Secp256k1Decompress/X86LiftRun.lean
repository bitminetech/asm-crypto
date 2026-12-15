import Proofs.Secp256k1Decompress.X86LiftEntry
import Proofs.Secp256k1Decompress.PointView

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

theorem Invocation.input_eq {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    LiftX.X86_64.inputBytes (liftedEntry s) = inputBytes s := by
  unfold LiftX.X86_64.inputBytes inputBytes
  rw [c.lift_ready.1.lift_geometry.2.1]
  exact input_equal c.input.extent rfl
    (fun p h => c.lift_ready.1.frame p (fun bad => c.stackInput p ⟨bad,h⟩))

def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ PointView m p r

def liftValue (s t : Cpu) : Prop :=
  decodedValue (LiftX.lift (inputBytes s)) (t.regs.get .rax) (byteView t.mem) (projective s).base

structure AfterLift (base : BitVec 64) (s t : Cpu) : Prop where
  pc : t.rip = base + 34#64
  stack : t.regs.get .rsp = (localsArea s).base
  destination : t.regs.get .rbp = (outputBuffer s).base
  frame : sameOutside s t
  spills : savedIntact s t
  value : liftValue s t
  live : t.ms = none

attribute [local irreducible] liftValue LiftX.lift inputBytes LiftX.X86_64.inputBytes LiftX.pointBytes liftedEntry LiftX.X86_64.outputBuffer PointAdd.encode

set_option maxHeartbeats 460000 in
private theorem decode_result (v : Cpu) (code : BitVec 64) (m : Arm64.Memory)
    (val : LiftX.X86_64.agrees v code m) :
    decodedValue (LiftX.lift (LiftX.X86_64.inputBytes v)) code m (LiftX.X86_64.outputBuffer v).base := by
  have bridge (q : Option PointMul.Point)
      (eq : LiftX.reference (LiftX.X86_64.inputBytes v) = q.map PointAdd.encode) :
      decodedValue q code m (LiftX.X86_64.outputBuffer v).base := by
    unfold LiftX.X86_64.agrees at val
    rw [eq] at val
    cases q with
    | none => exact val
    | some r =>
      change code = 0#64 ∧ LiftX.pointBytes m (LiftX.X86_64.outputBuffer v).base = PointAdd.encode r at val
      exact And.intro val.1 (point_view val.2)
  exact bridge _ rfl

attribute [local irreducible] decodedValue

theorem Invocation.lift_result {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u t : Cpu}
    (res : LiftX.X86_64.Result (liftBase base) (liftedEntry s) u)
    (ret : LiftX.X86_64.Returned (liftedEntry s) u t) :
    AfterLift base s t := by
  obtain ⟨entry,save⟩ := c.lift_ready
  obtain ⟨fr,_,dst,_⟩ := entry.lift_geometry
  have kept (p : BitVec 64) (h : ¬(regionSlice (stackBuffer s) 0 464).Contains p)
      (d : ¬(projective s).Contains p) :
      (byteView t.mem).cells p = (byteView (liftedEntry s).mem).cells p := by
    rw [ret.memory]
    apply res.frame.unchanged
    · change ¬(LiftX.X86_64.stackBuffer (liftedEntry s)).Contains p
      rw [fr]; exact h
    · change ¬(LiftX.X86_64.outputBuffer (liftedEntry s)).Contains p
      rw [dst]; exact d
  refine ⟨ret.pc.trans entry.link,?_,(ret.restored 1).trans entry.destination,?_,?_,?_,ret.live⟩
  · rw [ret.stack,entry.stack,BitVec.sub_add_cancel]
  · intro p outside
    apply Eq.trans _ (entry.frame p outside)
    exact kept p (mt (regionSlice_inside _ 0 464 c.stackRead.extent (by change 464 ≤ 688; decide) p) outside)
      (mt (regionSlice_inside _ 472 96 c.stackRead.extent (by change 472 + 96 ≤ 688; decide) p) outside)
  · intro p inside
    have fit : 640 + 48 ≤ (stackBuffer s).bytes := Nat.le_refl 688
    apply Eq.trans _ (save p inside)
    exact kept p (fun bad => regionSlices_disjoint _ 0 464 640 48 c.stackRead.extent (by decide) fit p ⟨bad,inside⟩)
      (fun bad => regionSlices_disjoint _ 472 96 640 48 c.stackRead.extent (by decide) fit p ⟨bad,inside⟩)
  · have v := decode_result _ _ _ res.value
    rw [c.input_eq,dst] at v
    simp only [liftValue,ret.status,ret.memory]
    exact v

def LiftRun (base : BitVec 64) (a : Authority) (s : Cpu) (events : List Crypto.X86_64.Event) : Prop :=
  ∃ u tr, LinkedReplay (LiftX.X86_64.family (liftBase base)) a (liftedEntry s) tr u ∧
    LiftX.X86_64.Observed (liftBase base) a (liftedEntry s) tr ∧
    LiftX.X86_64.Result (liftBase base) (liftedEntry s) u ∧
    events = tr ++ LiftX.X86_64.leaveTrace u

theorem Invocation.run_lift {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    ∃ t events, LinkedReplay (family base) a s (liftEvents s ++ events) t ∧
      LiftRun base a s events ∧ AfterLift base s t := by
  have k := c.lift_invocation
  obtain ⟨u,events,path,obs,r⟩ := k.body
  obtain ⟨last,ret⟩ := k.exit_path path r
  exact ⟨_,_,c.lift_path.append (embed_lift (path.append last)),⟨u,events,path,obs,r,rfl⟩,c.lift_result r ret⟩

end Crypto.Secp256k1.Decompress.X86_64
