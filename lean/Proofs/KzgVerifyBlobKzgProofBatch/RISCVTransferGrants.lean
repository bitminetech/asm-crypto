import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferSaved

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.Kzg.VerifyImpl.RISCV64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift mov add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

open Tail (Held Passed)
open Differences (tmp Generator)
open Crypto.BlsSkToPk (Literals install)
variable {c : Piece}

structure Access (ctx : Context) (c : Piece) (s : CPU) : Prop extends Records.Installed ctx s where
  select : Crypto.AES128CTR.RISCV64.DataGrants ((selectOps c).map core) s
  after : Records.Installed ctx (selected c s)
  rights : Grants (selected c s) (chunk c).words
  source : (⟨origin ctx.base s c,8*(chunk c).words⟩ : Region).Valid
  target : (⟨destAddr s c,8*(chunk c).words⟩ : Region).Valid
  apart : (⟨destAddr s c,8*(chunk c).words⟩ : Region).Disjoint (⟨origin ctx.base s c,8*(chunk c).words⟩ : Region)

def Access.site (g : Access ctx c s) (pc : s.pc = ctx.base + BitVec.ofNat 64 (start c)) :
    Site ctx c s := by
  obtain ⟨src,dst,num,pos,_,_⟩ := effect c s ctx.base pc
  refine ⟨⟨g.profile,pc,g.code,g.entry,g.select⟩,_,rfl,?_⟩
  refine ⟨g.profile,pos,g.after.code,g.after.entry,num,g.rights,?_,?_,?_⟩
  · rw [src]; exact g.source
  · rw [dst]; exact g.target
  · rw [src,dst]; exact g.apart

#print axioms Access.site
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
