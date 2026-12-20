import Proofs.KzgVerifyBlobKzgProofBatch.RowWrites
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHashPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEvalPair

import Proofs.KzgVerifyBlobKzgProofBatch.CallerWork
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcStart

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

open Crypto.BlsMillerLoop (Stack)
variable {caller : Caller.Layout} {v : Input} {frame : Stack}

theorem Site.effect (h : Site image base l k b c s) {events} (run : BlobRun h.invoke u events)
    (space : Caller.Space caller v frame)
    (scratch : l.row.scratch = caller.scratch v)
    (fits : 592 ≤ frame.depth) (stack : k = frame.child) :
    Caller.Effect caller v frame s.mem u.mem := by
  apply space.work h.ready.blob scratch fits
  intro p away _ temp out _
  rw [← stack] at away
  have no : ¬(scope image base s).exclusive p := by
    rintro ⟨r,hr,y⟩
    rcases h.args.writes r hr with rfl|rfl|rfl
    · exact out y
    · exact temp (l.inside h.ready.blob p y)
    · exact away y
  exact run.frame p no

#print axioms Site.effect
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

open Crypto.BlsMillerLoop (Stack)
variable {caller : Caller.Layout} {v : Input} {frame : Stack}

theorem Site.effect (h : Site base r b c machine s) {es} (run : BlobRun h.invoke t es)
    (space : Caller.Space caller v frame)
    (scratch : r.scratch = caller.scratch v)
    (fits : 800 ≤ frame.depth) (stack : s.reg 2 = frame.child) :
    Caller.Effect caller v frame s.mem t.mem := by
  apply space.work h.valid scratch fits
  intro p away _ temp _ out
  rw [← stack] at away
  have no : ¬((layoutAt s).area.Contains p ∨ (request s).writable p) := by
    rw [h.req,Evaluate.Request.writable]
    rintro (stack|scratch|dest)
    · exact away stack
    · exact temp scratch
    · exact out dest
  exact run.outside p no

#print axioms Site.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Evaluation

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations)
open PointArgs (Path)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

variable {eval : Bool} {l : Layout} {p : Placement} {base : BitVec 64} {s t : CPU}
open Crypto.BlsMillerLoop (Stack)
variable {caller : Caller.Layout} {v : Input} {frame : Stack}

theorem Start.effect (h : Start eval l p base s)
    (space : Caller.Space caller v frame)
    (scratch : l.row.scratch = caller.scratch v) :
    Caller.Effect caller v frame s.mem (launch eval p base s).mem := by
  apply space.work h.valid scratch (Nat.zero_le _)
  intro q _ _ off _ _
  cases eval
  · obtain ⟨path,pos,lr,info,stack,mem⟩ := Calculate.challenge base s h.profile h.pc h.code h.entry h.write h.frame
    rw [mem]
    exact Caller.tempOutside h.valid _ _ q off
  · obtain ⟨path,pos,lr,info,stack,mem⟩ := Calculate.evaluate base s h.profile h.pc h.code h.entry h.write h.frame
    rw [mem]
    exact Caller.tempOutside h.valid _ _ q off

#print axioms Start.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
