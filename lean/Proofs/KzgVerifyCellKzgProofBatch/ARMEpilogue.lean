import Proofs.KzgVerifyCellKzgProofBatch.ARMEarly
import Proofs.KzgVerifyCellKzgProofBatch.ARMFinish

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Epilogue

open Crypto.Kzg.BatchImages.ARM64 (startCode reportShort cellJump leave)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)

open Blocks (Context Installed Path)
open Crypto.Kzg.BatchImages.ARM64 (frameBase leave_effect)
open Finish (status)

def mark (s : State) := runDecoded status s
def finish (s : State) := runDecoded (leave .cell) (mark s)
def events (s : State) := decodedEvents status s ++ decodedEvents (leave .cell) (mark s)

variable {c : Context} {s t : State}

theorem marked (pos : s.pc = c.base + 1836#64) :
    (mark s).pc = c.base + 1840#64 ∧ (mark s).sp = s.sp ∧
    (mark s).mem = s.mem ∧ (mark s).status = s.status := by
  simp (config := {decide := true}) [mark,status,runDecoded,execInstWithSvc,execMoveWide,
    State.writeReg,State.writeReg64,State.advancePC,pos]
  bv_omega

structure Ready (c : Context) (s : State) : Prop where
  image : Installed c s
  pos : s.pc = c.base + 1836#64
  live : s.status = .Running
  read : ExitTrace.Readable (mark s)

theorem Ready.path (d : Ready c s) : Path c s (events s) (finish s) := by
  have m := marked d.pos
  have check : checkStraightLine (Calls.program .verify) 1836 status = true := by decide +kernel
  have ok := m.2.2.2.trans d.live
  have head : Path c s (decodedEvents status s) (mark s) :=
    Placed.sequence (instructions := status) (start := 1836) check d.pos d.image ok
  have tail : Blocks.Allowed c .restore (mark s) :=
    (leave_effect .cell _ d.read.1 d.read.2).2.1.trans ok
  have last := Blocks.step .restore (s := mark s) (c := c) m.1
    (Blocks.sameImage d.image m.2.2.1) tail
  exact head.append last

theorem length (s : State) : (events s).length = 9 := by rfl

theorem Ready.trace (d : Ready c s) (e : Ready c t)
    (stk : s.sp = t.sp)
    (ret : s.mem.read64 (frameBase .cell s + 8#64) =
      t.mem.read64 (frameBase .cell t + 8#64)) : events s = events t := by
  obtain ⟨p,b,m,_⟩ := marked d.pos
  obtain ⟨q,g,n,_⟩ := marked e.pos
  have pc := d.pos.trans e.pos.symm
  have same := p.trans q.symm
  have post := b.trans (stk.trans g.symm)
  have eq : decodedEvents status s = decodedEvents status t := by
    simp (config := {decide := true}) [status,decodedEvents,instructionObservation,
      dataAccesses,execInstWithSvc,execMoveWide,State.advancePC,State.writeReg,State.writeReg64,pc,stk]
  rw [events,events,eq]
  have slot (u : State) : frameBase .cell (mark u) = frameBase .cell u := by rfl
  have base : frameBase .cell s = frameBase .cell t := by simp only [frameBase,stk]
  rw [ExitTrace.return_events _ d.read,ExitTrace.return_events _ e.read,
    slot,slot,m,n,same,post,ret,base]

#print axioms Ready.trace
#print axioms marked
#print axioms Ready.path
#print axioms length
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Epilogue
