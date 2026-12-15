import Proofs.Secp256k1Decompress.RISCVResources
import Proofs.Secp256k1LiftX.RISCVNative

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

def savedIntact (s u : CPU) : Prop :=
  ∀ p, (savedArea s).Contains p → u.mem.cells p = (opened s).mem.cells p

def inputBytes (s : CPU) := LiftX.bytesAt s.mem (inputBuffer s).base

def liftedEntry (s : CPU) := Child.lift.entered (dispatch s)

def liftEvents (s : CPU) := startTrace s ++ blockTrace Child.lift.ops (dispatch s)

theorem Invocation.lift_position {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    (dispatch s).pc = base + 36#64 := by
  rw [c.dispatched.pc,c.saved.pc,c.pc,BitVec.add_assoc]
  rfl

theorem Invocation.lift_path {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    Replay (imagesAt base) s (liftEvents s) (liftedEntry s) := by
  exact c.start_path.append (Child.lift.replay c c.start_path c.lift_position)

theorem Invocation.lift_ready {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    Ready false base s (liftedEntry s) ∧ savedIntact s (liftedEntry s) := by
  have d := c.dispatched
  have v := c.saved
  have sp := d.stack.trans v.stack
  have e := Child.lift.entry (base := base) (s := dispatch s) c.lift_position
  have same (p : BitVec 64) :
      (liftedEntry s).mem.cells p = (opened s).mem.cells p := by
    unfold liftedEntry
    rw [e.memory,d.memory]
  refine ⟨⟨e.pc,?_,?_,?_,e.destination.trans (d.output.trans v.output),e.link,?_⟩,?_⟩
  · exact e.stack.trans sp
  · exact e.first.trans (d.input.trans v.input)
  · exact e.result.trans (d.target.trans v.stack)
  · intro p outside
    exact (same p).trans (v.outside p (mt (c.saved_inside p) outside))
  · intro p h
    exact same p

theorem Invocation.lift_invocation {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    LiftX.RISCV64.Invocation (liftBase base) (liftedEntry s) :=
  c.lift_child c.lift_path c.lift_ready.1

end Crypto.Secp256k1.Decompress.RISCV64
