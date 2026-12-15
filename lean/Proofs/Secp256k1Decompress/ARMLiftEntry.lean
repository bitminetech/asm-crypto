import Proofs.Secp256k1Decompress.ARMResources
import Proofs.Secp256k1LiftX.ARMNative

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

def savedIntact (s u : State) : Prop :=
  ∀ p, (savedArea s).Contains p → u.mem.cells p = (opened s).mem.cells p

def inputBytes (s : State) := LiftX.bytesAt s.mem (inputBuffer s).base

def liftedEntry (s : State) := Child.lift.entered (dispatch s)

def liftEvents (s : State) := startTrace s ++ Child.lift.events (dispatch s)

theorem Invocation.lift_position {base : BitVec 64} {s : State} (c : Invocation base s) :
    (dispatch s).pc = base + 48#64 := by
  rw [c.dispatched.pc,c.saved.pc,c.start,BitVec.add_assoc]
  rfl

theorem Invocation.lift_path {base : BitVec 64} {s : State} (c : Invocation base s) :
    LinkedExecution (imagesAt base) s (liftEvents s) (liftedEntry s) := by
  exact c.start_path.append (Child.lift.linked c.lift_position
    (c.start_path.keeps_code (c.loaded .main)) (c.dispatched.live.trans c.saved.live))

theorem Invocation.lift_ready {base : BitVec 64} {s : State} (c : Invocation base s) :
    Ready false base s (liftedEntry s) ∧ savedIntact s (liftedEntry s) := by
  have d := c.dispatched
  have v := c.saved
  have sp := d.stack.trans v.stack
  have e := Child.lift.prepared (base := base) (s := dispatch s) c.lift_position
  have same (p : BitVec 64) :
      (liftedEntry s).mem.cells p = (opened s).mem.cells p := by
    unfold liftedEntry
    rw [e.memory,d.memory]
  refine ⟨⟨e.pc,?_,?_,?_,e.destination.trans (d.output.trans v.output),e.link,?_,e.live.trans (d.live.trans v.live)⟩,?_⟩
  · exact e.stack.trans sp
  · exact e.first.trans (d.input.trans v.input)
  · exact e.output.trans (d.target.trans v.stack)
  · intro p outside
    exact (same p).trans (v.outside p (mt (c.saved_inside p) outside))
  · intro p h
    exact same p

theorem Invocation.lift_invocation {base : BitVec 64} {s : State} (c : Invocation base s) :
    LiftX.ARM64.Invocation (liftBase base) (liftedEntry s) :=
  c.lift_child c.lift_path c.lift_ready.1

end Crypto.Secp256k1.Decompress.ARM64
