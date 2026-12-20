import Proofs.KzgVerifyBlobKzgProofBatch.RowWrites
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHashPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEvalPair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4300000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash
open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.Challenge.RISCV64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout Ready Data reads writes Buffers)

open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages (hash_scalar)

variable {image : Challenge.RISCV64.Image} {base k : BitVec 64} {l : Layout}
  {b cBlob : Blob} {c other : Bytes48} {s t u : CPU}

theorem Site.writes (h : Site image base l k b c s) {events} (run : BlobRun h.invoke u events) :
    l.row.Writes .zs s.mem u.mem := by
  intro p inside temp out
  have no : ¬(scope image base s).exclusive p := by
    rintro ⟨r,hr,y⟩
    rcases h.args.writes r hr with rfl|rfl|rfl
    · exact out y
    · exact temp (l.inside h.ready.blob p y)
    · exact h.ready.scratch p ⟨y,inside⟩
  exact run.frame p no

theorem Site.inputs (h : Site image base l k b c s) {events} (run : BlobRun h.invoke u events)
    (parsed : BlobRow.Parsed l.row b s.mem 0) :
    l.row.Inputs b c u.mem :=
  (h.writes run).inputs h.ready.blob parsed (h.value run).2.2

#print axioms Site.writes
#print axioms Site.inputs
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.Baseline (Authority)
open Crypto.Kzg.Evaluate.RISCV64
open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)

variable {base : BitVec 64} {r : BlobRow} {b : Blob} {c : Bytes48} {s t : CPU}
  {machine other : Machine}

theorem Site.writes (h : Site base r b c machine s) {es} (run : BlobRun h.invoke t es) :
    r.Writes .ys s.mem t.mem := by
  intro p inside temp out
  have no : ¬((layoutAt s).area.Contains p ∨ (request s).writable p) := by
    rw [h.req,Evaluate.Request.writable]
    rintro (stack|scratch|dest)
    · exact h.away p ⟨stack,inside⟩
    · exact temp scratch
    · exact out dest
  exact run.outside p no

theorem Site.results (h : Site base r b c machine s) {es} (run : BlobRun h.invoke t es) :
    BatchInverse.residue t.mem r.z.base = FrInverse.encodeValue (computeChallenge b ⟨c⟩) ∧
    BatchInverse.residue t.mem r.y.base = FrInverse.encodeValue (r.evaluation.answer s.mem) :=
  ⟨(h.writes run).advance h.valid h.inputs,(h.value run).2.2.2.2.2⟩

#print axioms Site.writes
#print axioms Site.results
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation
