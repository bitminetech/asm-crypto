import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderState

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute execute_append)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open PointArgs (Path)

def log (s : CPU) := observations (ops.map core) s

structure Start (p : Placement) (base : Address) (s : CPU) (r : Region) (n : Nat) : Prop
    extends Entry s r n where
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + 332#64
  code : Placed.Installed p base s
  exec : CodeGrants (Calls.bytes p) base s
  grants : DataGrants (ops.map core) s

variable {p : Placement} {base : Address} {s t : CPU}
    {r : Region} {n cap : Nat} {v : Input} {batch : Batch}

theorem Entry.begin_loop (h : Entry s r v.blobs.size) (ready : Ready r v.capacity v.blobs.size)
    (rows : Rows v r s.mem v.blobs.size batch) :
    Transcript.Progress v r (out s).mem batch 0 := by
  have start := Transcript.begin_loop ready rows
  refine start.keep ready ?_
  intro q hit
  rw [(h.result ready).2.2.2.2.2]
  exact BlsPairingCheck.outside_store _ _ h.slot q (fun bad => h.away q ⟨bad,hit⟩)

theorem Start.run (h : Start p base s r n) :
    Path p base s (log s) (out s) := by
  have path := Placed.fragment_replay (linked h.profile) h.pc h.code h.exec h.grants
  rw [Crypto.AES128CTR.RISCV64.run_core,decoded] at path
  exact path

theorem log_length (s : CPU) : (log s).length = 38 := by rfl

#print axioms Entry.begin_loop
#print axioms Start.run
#print axioms log_length
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
