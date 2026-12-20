import Proofs.KzgVerifyBlobKzgProofBatch.X86TransferSaved

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.Kzg.VerifyImpl.X86_64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

open Tail (Held Passed)
open Differences (tmp Generator)
open Crypto.BlsSkToPk (Literals install)
variable {c : Piece}

structure Access (ctx : Context) (c : Piece) (s : Cpu) : Prop extends Records.Installed ctx s where
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s (selectOps c)
  rights : Crypto.BlsSkToPk.X86_64.WordGrants ctx.auth (origin ctx.base s c) (destAddr s c) (chunk c).words
  source : (⟨origin ctx.base s c,8*(chunk c).words⟩ : Region).Valid
  target : (⟨destAddr s c,(chunk c).targetBytes⟩ : Region).Valid
  apart : (⟨destAddr s c,(chunk c).targetBytes⟩ : Region).Disjoint (⟨origin ctx.base s c,8*(chunk c).words⟩ : Region)

def Access.site (g : Access ctx c s) (pc : s.rip = ctx.base + BitVec.ofNat 64 (start c)) (live : s.ms = none) :
    Site ctx c s := by
  obtain ⟨src,dst,pos,_,ram,alive⟩ := effect c s ctx.base pc live
  refine ⟨⟨g.profile,pc,g.code,g.entry,live,g.ready⟩,_,rfl,?_⟩
  refine ⟨g.profile,pos,?_,⟨g.entry.code,g.entry.separate⟩,alive,?_,?_,?_,?_⟩
  · unfold Crypto.X86_64.FieldReplay.loaded
    rw [ram]
    exact g.code
  · rw [src]; exact g.source
  · rw [dst]; exact g.target
  · rw [src,dst]; exact g.apart
  · rw [src,dst]; exact g.rights

#print axioms Access.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
