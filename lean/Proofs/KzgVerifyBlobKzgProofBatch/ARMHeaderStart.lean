import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderState

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def log (s : State) := decodedEvents ops s

structure Start (p : Placement) (base : Address) (s : State) (r : Region) (n : Nat) : Prop
    extends Entry s r n where
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + 380#64
  live : s.status = .Running
  code : (Calls.program p base).CodeLoaded s.mem

variable {p : Placement} {base : Address} {s t : State}
    {r : Region} {n cap : Nat} {v : Input} {batch : Batch}

theorem Entry.begin_loop (h : Entry s r v.blobs.size) (ready : Ready r v.capacity v.blobs.size)
    (rows : Rows v r s.mem v.blobs.size batch) :
    Transcript.Progress v r (out s).mem batch 0 := by
  have start := Transcript.begin_loop ready rows
  rw [(h.result ready).2.2.2.2.2.2]
  exact start

theorem Start.run (h : Start p base s r n) (ready : Ready r cap n) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log s) (out s) := by
  have live := (h.toEntry.result ready).2.2.2.2.2.1.trans h.live
  rw [← decoded] at live ⊢
  exact PointArgs.sequence (linked h.profile) h.pc h.code live

theorem log_length (s : State) : (log s).length = 16 := by rfl

#print axioms Entry.begin_loop
#print axioms Start.run
#print axioms log_length
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
