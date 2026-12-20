import Proofs.KzgBatchInverse.ARMSeedTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedCopy

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Weights (cell Literal Write usable)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Bls (Fr)

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Kzg.BatchInverse.ARM64 (literal_events blockEvents copied_effect)
open Crypto.Kzg.FrInverse.ARM64 (copyAt)
open Crypto.ARM64.Linked (LinkedExecution)

def events (s : State) := decodedEvents ops s
variable {ctx : Context} {r : Region} {n cap : Nat} {s t : State}

theorem Start.run (h : Start ctx r n s) (ready : Ready r cap n) (pos : 0 < n) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (events s) (out s) :=
  PointArgs.sequence (placed h.profile) h.pc h.image (h.effect ready pos).2.2.1

def beforeReset (s : State) := runDecoded (selectOps ++ (copyAt 0 ++ copyAt 16)) s

theorem Start.record (h : Start ctx r n s) (ready : Ready r cap n) (pos : 0 < n) :
    events s = decodedEvents selectOps s ++
      blockEvents (ctx.base+604#64) s.sp (literal ctx.base) (cell r n 0 false).base true ++
      decodedEvents reset (beforeReset s) ∧
    (beforeReset s).pc = ctx.base+620#64 ∧ (beforeReset s).sp = s.sp := by
  obtain ⟨a,b,pc,mem,sp,_⟩ := selected s _ h.pc
  rw [h.dest] at b
  have c := copied_effect (runDecoded selectOps s) (by rw [a];exact h.pool.valid)
    (by rw [b];exact (usable ready pos false).valid) (by rw [a,b];exact h.pool.free ready pos)
    (by rw [mem,a];exact h.reads) (by rw [mem,b];exact h.writes)
  refine ⟨?_,?_,?_⟩
  · rw [events,ops,decodedEvents_append,decodedEvents_append,literal_events _
      (by rw [mem,a];exact h.reads) (by rw [mem,b];exact h.writes),pc,sp,a,b];rfl
  · rw [beforeReset,run_append,c.pc,pc,BitVec.add_assoc];rfl
  · rw [beforeReset,run_append,c.stack,sp]

theorem Start.trace (h : Start ctx r n s) (g : Start ctx r n t)
    (ready : Ready r cap n) (pos : 0 < n) (stack : s.sp = t.sp) :
    events s = events t := by
  obtain ⟨l,pc,sp⟩ := h.record ready pos
  obtain ⟨k,pc',sp'⟩ := g.record ready pos
  rw [l,k]
  simp (config := {decide := true}) [selectOps,reset,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,execMoveWide,evalAddSub,State.writeReg,State.writeReg64,
    State.advancePC,h.pc,g.pc,pc,pc',sp,sp',stack]

#print axioms Start.record
#print axioms Start.trace
#print axioms Start.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
