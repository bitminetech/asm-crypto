import Proofs.KzgVerifyBlobKzgProofBatch.RowWrites
import Proofs.KzgVerifyBlobKzgProofBatch.X86HashPair
import Proofs.KzgVerifyBlobKzgProofBatch.X86EvalPair

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4300000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Hash
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.Challenge.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout Ready Data reads writes Buffers)

open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages (hash_scalar)

variable {image : Challenge.X86_64.Image} {base k : BitVec 64} {l : Layout}
  {b cBlob : Blob} {c other : Bytes48} {s t u : Cpu} {auth right : Authority}

theorem Site.writes (h : Site image base l k b c auth s) {events} (run : BlobRun h.invoke u events) :
    l.row.Writes .zs (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  intro p inside temp out
  have no : ¬(scope image base s).exclusive p := by
    rintro ⟨r,hr,y⟩
    rcases h.args.writes r hr with rfl|rfl|rfl
    · exact out y
    · exact temp (l.inside h.ready.blob p y)
    · exact h.ready.scratch p ⟨y,inside⟩
  change some (none,u.mem.read p) = some (none,s.mem.read p)
  exact congrArg (fun b => some (none,b)) (run.frame p no)

theorem Site.inputs (h : Site image base l k b c auth s) {events} (run : BlobRun h.invoke u events)
    (parsed : BlobRow.Parsed l.row b (Crypto.X86_64.byteView s.mem) 0) :
    l.row.Inputs b c (Crypto.X86_64.byteView u.mem) :=
  (h.writes run).inputs h.ready.blob parsed (h.value run).2.2

#print axioms Site.writes
#print axioms Site.inputs
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Hash

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Evaluation
open X86
open Crypto.Baseline (Authority)
open Crypto.Kzg.Evaluate.X86_64
open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)

variable {base : BitVec 64} {r : BlobRow} {b : Blob} {c : Bytes48} {s t : Cpu}
  {adx : Bool} {auth right : Authority}

theorem Site.writes (h : Site base r b c adx auth s) {es} (run : BlobRun h.invoke t es) :
    r.Writes .ys (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) := by
  intro p inside temp out
  have no : ¬((layoutAt s).area.Contains p ∨ (request s).writable p) := by
    rw [h.req,Evaluate.Request.writable]
    rintro (stack|scratch|dest)
    · exact h.away p ⟨stack,inside⟩
    · exact temp scratch
    · exact out dest
  change some (none,t.mem.read p) = some (none,s.mem.read p)
  exact congrArg (fun b => some (none,b)) (run.outside p no)

theorem Site.results (h : Site base r b c adx auth s) {es} (run : BlobRun h.invoke t es) :
    BatchInverse.residue (Crypto.X86_64.byteView t.mem) r.z.base = FrInverse.encodeValue (computeChallenge b ⟨c⟩) ∧
    BatchInverse.residue (Crypto.X86_64.byteView t.mem) r.y.base = FrInverse.encodeValue (r.evaluation.answer (Crypto.X86_64.byteView s.mem)) :=
  ⟨(h.writes run).advance h.valid h.inputs,(h.value run).2.2.2.2.2⟩

#print axioms Site.writes
#print axioms Site.results
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Evaluation
