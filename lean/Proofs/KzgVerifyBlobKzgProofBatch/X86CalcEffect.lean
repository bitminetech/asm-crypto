import Proofs.KzgVerifyBlobKzgProofBatch.RowWrites
import Proofs.KzgVerifyBlobKzgProofBatch.X86HashPair
import Proofs.KzgVerifyBlobKzgProofBatch.X86EvalPair

import Proofs.KzgVerifyBlobKzgProofBatch.CallerWork
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcStart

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

open Crypto.BlsMillerLoop (Stack)
variable {caller : Caller.Layout} {v : Input} {frame : Stack}

theorem Site.effect (h : Site image base l k b c auth s) {events} (run : BlobRun h.invoke u events)
    (space : Caller.Space caller v frame)
    (scratch : l.row.scratch = caller.scratch v)
    (fits : 568 ≤ frame.depth) (stack : k = frame.child) :
    Caller.Effect caller v frame (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  apply space.work h.ready.blob scratch fits
  intro p away _ temp out _
  rw [← stack] at away
  have no : ¬(scope image base s).exclusive p := by
    rintro ⟨r,hr,y⟩
    rcases h.args.writes r hr with rfl|rfl|rfl
    · exact out y
    · exact temp (l.inside h.ready.blob p y)
    · exact away y
  change some (none,u.mem.read p) = some (none,s.mem.read p)
  exact congrArg (fun b => some (none,b)) (run.frame p no)

#print axioms Site.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Hash

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Evaluation
open X86
open Crypto.Baseline (Authority)
open Crypto.Kzg.Evaluate.X86_64
open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)

variable {base : BitVec 64} {r : BlobRow} {b : Blob} {c : Bytes48} {s t : Cpu}
  {adx : Bool} {auth right : Authority}

open Crypto.BlsMillerLoop (Stack)
variable {caller : Caller.Layout} {v : Input} {frame : Stack}

theorem Site.effect (h : Site base r b c adx auth s) {es} (run : BlobRun h.invoke t es)
    (space : Caller.Space caller v frame)
    (scratch : r.scratch = caller.scratch v)
    (fits : 520 ≤ frame.depth) (stack : s.regs.get .rsp = frame.child) :
    Caller.Effect caller v frame (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) := by
  apply space.work h.valid scratch fits
  intro p away _ temp _ out
  rw [← stack] at away
  have no : ¬((layoutAt s).area.Contains p ∨ (request s).writable p) := by
    rw [h.req,Evaluate.Request.writable]
    rintro (stack|scratch|dest)
    · exact away stack
    · exact temp scratch
    · exact out dest
  change some (none,t.mem.read p) = some (none,s.mem.read p)
  exact congrArg (fun b => some (none,b)) (run.outside p no)

#print axioms Site.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Evaluation

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.CellChallenge.X86_64 (Form observes supported supported_form eventsFor Ready word_linear)
open Crypto.ChaCha20.X86_64 (execute)

open Block (family replay_sequence)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

variable {eval : Bool} {l : Layout} {p : Placement} {base : BitVec 64} {adx : Bool} {rights other : Authority} {s t : Cpu}
open Crypto.BlsMillerLoop (Stack)
variable {caller : Caller.Layout} {v : Input} {frame : Stack}

theorem Start.effect (h : Start eval l p base adx rights s)
    (space : Caller.Space caller v frame)
    (scratch : l.row.scratch = caller.scratch v)
    (stack : PointArgs.sp s - 8#64 = frame.child) (len : frame.link = 8) :
    Caller.Effect caller v frame (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView (launch eval p base s).mem) := by
  apply space.work h.valid scratch (Nat.zero_le _)
  intro q _ slot off _ _
  cases eval
  · obtain ⟨_,_,_,_,mem,_⟩ := Calculate.challenge adx base s rights h.placed h.pc h.image h.text h.live h.ready h.can h.push h.frame
    rw [mem,Crypto.X86_64.byteView_write64,Crypto.X86_64.byteView_write64]
    refine Eq.trans (BlsPairingCheck.outside_store _ _ h.safe q ?_) (Caller.tempOutside h.valid _ _ q off)
    rw [stack,← len]
    exact slot
  · obtain ⟨_,_,_,_,mem,_⟩ := Calculate.evaluate adx base s rights h.placed h.pc h.image h.text h.live h.ready h.can h.push h.frame
    rw [mem,Crypto.X86_64.byteView_write64,Crypto.X86_64.byteView_write64]
    refine Eq.trans (BlsPairingCheck.outside_store _ _ h.safe q ?_) (Caller.tempOutside h.valid _ _ q off)
    rw [stack,← len]
    exact slot

#print axioms Start.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
