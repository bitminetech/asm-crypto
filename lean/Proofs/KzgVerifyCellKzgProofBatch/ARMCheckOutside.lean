import Proofs.KzgVerifyCellKzgProofBatch.ARMJourneyUnpublished
import Proofs.KzgVerifyCellKzgProofBatch.PacketPreserve
import Proofs.KzgVerifyCellKzgProofBatch.ARMFinish

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {a : Values}

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.BlsPairingCheck.ARM64 (Call buffers memory Allowed instructionBound)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
variable {z y : State} {p : Address}
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}


open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
variable {child : Call (CellRoutine.target Finish.site c.base)}

theorem Check.stackInside (d : Check c l v z s child) :
    Within (Crypto.BlsPairingCheck.ARM64.stack child.cpu).full (stack z).full := by
  have sp := d.fields.2.2.2.1
  have eq : child.cpu.sp = (stack z).child := by
    rw [sp]
    exact (BitVec.sub_zero _).symm
  change Within (Crypto.HMACSHA256.stackRegion (child.cpu.sp) 3856) _
  rw [eq]
  exact Stack.child_in d.room.space.room (by change 3856 ≤ 3856; decide)

theorem Check.outside (d : Check c l v z s child)
    (pkt : Packet (Assembly.pairs (l.scratch v)) s.mem v a)
    {out : Crypto.ARM64.CallFrame.State} (res : child.Result out) (q : Address) (held : child.sc.protected q)
    (free : ¬(stack z).full.Contains q) (away : ¬(l.scratch v).Contains q)
    (miss : ¬l.out.Contains q) :
    out.cpu.mem.cells q = s.mem.cells q := by
  have args := (d.call pkt).args
  have w := d.room.space.valid.workspace d.room.ready.space
  have space := w.space
  have scratch := w.usable 269864 4608 (by decide) (by omega)
  have safe : ¬BlsPairingCheck.written (buffers child.cpu)
      (Crypto.BlsPairingCheck.ARM64.stack child.cpu).full q := by
    rw [args]
    rintro (hit | hit | hit)
    · exact miss hit
    · exact away (scratch.inside q hit)
    · exact free (d.stackInside q hit)
  refine (res.published.frame q held safe).trans ?_
  rw [d.cpu]
  exact d.here.stackOnly q free

#print axioms Check.stackInside
#print axioms Check.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
