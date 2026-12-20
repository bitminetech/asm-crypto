import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferSaved

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.Kzg.VerifyImpl.ARM64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Tail (Held Passed)
open Differences (tmp Generator)
open Crypto.BlsSkToPk (Literals install)
variable {c : Piece}

structure Access (ctx : Context) (c : Piece) (s : State) : Prop extends Records.Installed ctx s where
  rights : Crypto.BlsG1Neg.ARM64.WordGrants s.mem (origin ctx.base s c) (destAddr s c) (chunk c).words
  source : (⟨origin ctx.base s c,8*(chunk c).words⟩ : Region).Valid
  target : (⟨destAddr s c,8*(chunk c).words⟩ : Region).Valid
  apart : (⟨destAddr s c,8*(chunk c).words⟩ : Region).Disjoint (⟨origin ctx.base s c,8*(chunk c).words⟩ : Region)

def Access.site (g : Access ctx c s) (pc : s.pc = ctx.base + BitVec.ofNat 64 (start c)) (live : s.status = .Running) :
    Site ctx c s := by
  obtain ⟨src,dst,pos,_,ram,alive⟩ := effect c s ctx.base pc
  refine ⟨⟨g.profile,pc,g.code,live⟩,_,rfl,?_⟩
  refine ⟨g.profile,pos,?_,alive.trans live,?_,?_,?_,?_⟩
  · rw [ram]; exact g.code
  · rw [src,dst,ram]; exact g.rights
  · rw [src]; exact g.source
  · rw [dst]; exact g.target
  · rw [src,dst]; exact g.apart

#print axioms Access.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
