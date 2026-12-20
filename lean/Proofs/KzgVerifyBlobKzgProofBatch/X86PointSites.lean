import Proofs.KzgVerifyBlobKzgProofBatch.X86PointGrants

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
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

open Tail (Held Passed)
open PointSetup (Kind)
open Differences (multiple)
variable {kind : Kind} {tr : Trace}

structure MultiplyAt (ctx : Context) (s : Cpu) : Prop where
  args : Access ctx .mul s
  callee : MulGrant ctx (entry ctx .mul s)

structure AddAt (ctx : Context) (p : Bool) (s : Cpu) : Prop where
  args : Access ctx (addition p) s
  callee : SumGrant ctx p (entry ctx (addition p) s)

def MultiplyAt.site (g : MultiplyAt ctx s) (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller))
    (pos : s.rip = ctx.base + BitVec.ofNat 64 (Transport.stop .one)) (live : s.ms = none) :
    MulSetup ctx (l.scratch v) v.blobs.size i s := by
  let h : Front ctx (l.scratch v) v.blobs.size i .mul s :=
    g.args.front d space (by decide) (by simp) pos live
  exact ⟨h,g.callee.available (h.child d) space⟩

def AddAt.site (g : AddAt ctx false s) (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller))
    (idx : Loops.index s = BitVec.ofNat 64 i)
    (pos : s.rip = GeneratorMul.link ctx) (live : s.ms = none) :
    SumSetup ctx (l.scratch v) v.blobs.size i false s := by
  let h := g.args.front d space (by decide) (fun _ => idx) pos live
  exact ⟨h,g.callee.available (h.child d) space⟩

theorem MulRun.pc (run : MulRun ctx (l.scratch v) v.blobs.size i s tr t) : t.rip = GeneratorMul.link ctx := by
  cases run with
  | mk _ _ effect _ => exact effect.pc

theorem SumRun.pc (run : SumRun ctx (l.scratch v) v.blobs.size i p s tr t) : t.rip = PointAdd.link ctx p := by
  cases run with
  | mk _ _ effect _ => exact effect.pc

#print axioms MultiplyAt.site
#print axioms AddAt.site
#print axioms MulRun.pc
#print axioms SumRun.pc
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
