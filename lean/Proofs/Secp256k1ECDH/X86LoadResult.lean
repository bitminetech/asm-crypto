import Proofs.Secp256k1ECDH.X86LoadResources
import Proofs.Secp256k1Decompress.PointView

namespace Crypto.Secp256k1.ECDH.X86_64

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


open Crypto.Secp256k1.Decompress (input_equal PointView point_view)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (byteView_write64)
open Crypto.P256.PointLoad.X86_64 (view_cells)
theorem start_preserved {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    (e : LoadStarted base s u) (p : Val) (away : ¬(regionSlice (frame s) 912 8).Contains p) :
    (byteView u.mem).cells p = (byteView (framed s).mem).cells p := by
  have v := regionSlice_valid _ 912 8 c.stackWrite.valid (by change 920 ≤ 1264; decide)
  have dist := caller_outside_delta _ v p away
  have addr : s.regs.get .rsp - 352#64 = (frame s).base + 912#64 := by
    change _ = s.regs.get .rsp - 1264#64 + 912#64
    bv_omega
  rw [e.memory,addr,byteView_write64]
  exact write64_cells_outside _ _ _ _ dist

theorem start_outside {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    (e : LoadStarted base s u) (p : Val) (away : ¬(frame s).Contains p) :
    (byteView u.mem).cells p = (byteView s.mem).cells p :=
  (start_preserved c e p (fun h => away (regionSlice_inside _ 912 8 c.stackRead.valid
    (by change 920 ≤ 1264; decide) p h))).trans (view_cells _ _ p (framed_outside c p away))

def savedIntact (s u : Cpu) : Prop :=
  ∀ p, (regionSlice (stackBuffer s) 1216 48).Contains p → (byteView u.mem).cells p = (byteView (framed s).mem).cells p

theorem start_kept {base : BitVec 64} {a : Authority} {s u : Cpu}
    (h : Initial base a s) (e : LoadStarted base s u) :
    sameOutside s u ∧ savedIntact s u := by
  refine ⟨start_outside h e,fun p inside => start_preserved h e p ?_⟩
  exact fun bad => regionSlices_disjoint _ 912 8 1216 48 h.stackRead.valid (by decide)
    (by change 1264 ≤ 1264; decide) p ⟨bad,inside⟩

theorem LiftRequirements.input_eq {base : BitVec 64} {a : Authority} {s : Cpu} (c : LiftRequirements base a s) (h : Initial base a s) (place : Placement base a s) :
    LiftX.X86_64.inputBytes (loadStart s) = initialKey s := by
  unfold LiftX.X86_64.inputBytes initialKey
  rw [(load_started h place).lift_geometry.2.1]
  exact input_equal c.input.extent rfl
    (fun p inside => (start_kept h (load_started h place)).1 p (fun bad => c.stackInput p ⟨bad,inside⟩))

def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ PointView m p r

def liftValue (s t : Cpu) : Prop :=
  decodedValue (LiftX.lift (initialKey s)) (t.regs.get .rax) (byteView t.mem) (projective s).base

structure AfterLift (base : BitVec 64) (s t : Cpu) : Prop where
  pc : t.rip = base + 39#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 344#64
  input : t.regs.get .rbx = s.regs.get .rsi
  output : t.regs.get .rbp = s.regs.get .rdx
  frame : sameOutside s t
  spills : savedIntact s t
  value : liftValue s t
  live : t.ms = none

attribute [local irreducible] liftValue LiftX.lift initialKey LiftX.X86_64.inputBytes LiftX.pointBytes loadStart LiftX.X86_64.outputBuffer PointAdd.encode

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

theorem LiftRequirements.lift_result {base : BitVec 64} {a : Authority} {s : Cpu} (c : LiftRequirements base a s) (h : Initial base a s) (place : Placement base a s) {u t : Cpu}
    (res : LiftX.X86_64.Result (liftBase base) (loadStart s) u)
    (ret : LiftX.X86_64.Returned (loadStart s) u t) :
    AfterLift base s t := by
  have entry := load_started h place
  obtain ⟨away,save⟩ := start_kept h entry
  obtain ⟨fr,_,dst,_⟩ := entry.lift_geometry
  have kept (p : BitVec 64) (h : ¬(regionSlice (stackBuffer s) 448 464).Contains p)
      (d : ¬(projective s).Contains p) :
      (byteView t.mem).cells p = (byteView (loadStart s).mem).cells p := by
    rw [ret.memory]
    apply res.frame.unchanged
    · change ¬(LiftX.X86_64.stackBuffer (loadStart s)).Contains p
      rw [fr]; exact h
    · change ¬(LiftX.X86_64.outputBuffer (loadStart s)).Contains p
      rw [dst]; exact d
  refine ⟨ret.pc.trans entry.link,?_,(ret.restored 0).trans entry.input,(ret.restored 1).trans entry.output,?_,?_,?_,ret.live⟩
  · rw [ret.stack,entry.stack]; bv_omega
  · intro p outside
    apply Eq.trans _ (away p outside)
    exact kept p (mt (regionSlice_inside _ 448 464 c.stackRead.extent (by change 448 + 464 ≤ 1264; decide) p) outside)
      (mt (regionSlice_inside _ 952 96 c.stackRead.extent (by change 952 + 96 ≤ 1264; decide) p) outside)
  · intro p inside
    have fit : 1216 + 48 ≤ (stackBuffer s).bytes := by change 1264 ≤ 1264; decide
    apply Eq.trans _ (save p inside)
    exact kept p (fun bad => regionSlices_disjoint _ 448 464 1216 48 c.stackRead.extent (by decide) fit p ⟨bad,inside⟩)
      (fun bad => regionSlices_disjoint _ 952 96 1216 48 c.stackRead.extent (by decide) fit p ⟨bad,inside⟩)
  · have v := decode_result _ _ _ res.value
    rw [c.input_eq h place,dst] at v
    simp only [liftValue,ret.status,ret.memory]
    exact v

def LiftRun (base : BitVec 64) (a : Authority) (s : Cpu) (events : List Crypto.X86_64.Event) : Prop :=
  ∃ u tr, LinkedReplay (LiftX.X86_64.family (liftBase base)) a (loadStart s) tr u ∧
    LiftX.X86_64.Observed (liftBase base) a (loadStart s) tr ∧
    LiftX.X86_64.Result (liftBase base) (loadStart s) u ∧
    events = tr ++ LiftX.X86_64.leaveTrace u

theorem LiftRequirements.run_lift {base : BitVec 64} {a : Authority} {s : Cpu} (c : LiftRequirements base a s) (h : Initial base a s) (place : Placement base a s) :
    ∃ t events, LinkedReplay (family base) a (loadStart s) events t ∧
      LiftRun base a s events ∧ AfterLift base s t := by
  have e := load_started h place
  have k := c.lift_child (start_replay h) e (start_kept h e).1
  obtain ⟨u,events,path,obs,r⟩ := k.body
  obtain ⟨last,ret⟩ := k.exit_path path r
  exact ⟨_,_,embed_lift (path.append last),⟨u,events,path,obs,r,rfl⟩,c.lift_result h place r ret⟩

end Crypto.Secp256k1.ECDH.X86_64
