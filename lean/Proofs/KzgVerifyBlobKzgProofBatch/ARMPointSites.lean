import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointGrants

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront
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

open Tail (Held Passed)
open PointSetup (Kind)
open Differences (multiple)
variable {kind : Kind} {tr : Trace}

structure MultiplyAt (ctx : Context) (s : State) : Prop where
  args : Access ctx .mul s
  callee : MulGrant ctx (entry ctx .mul s)

structure AddAt (ctx : Context) (p : Bool) (s : State) : Prop where
  args : Access ctx (addition p) s
  callee : SumGrant ctx p (entry ctx (addition p) s)

def MultiplyAt.site (g : MultiplyAt ctx s) (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller))
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (Transport.stop .one)) (live : s.status = .Running) :
    MulSetup ctx (l.scratch v) v.blobs.size i s := by
  let h : Front ctx (l.scratch v) v.blobs.size i .mul s :=
    g.args.front d (by decide) (by simp) pos live
  exact ⟨h,g.callee.available (h.child d) space⟩

def AddAt.site (g : AddAt ctx false s) (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller))
    (idx : s.readReg64 .x26 = BitVec.ofNat 64 i)
    (pos : s.pc = GeneratorMul.link ctx) (live : s.status = .Running) :
    SumSetup ctx (l.scratch v) v.blobs.size i false s := by
  let h := g.args.front d (by decide) (fun _ => idx) pos live
  exact ⟨h,g.callee.available (h.child d) space⟩

theorem MulRun.pc (run : MulRun ctx (l.scratch v) v.blobs.size i s tr t) : t.pc = GeneratorMul.link ctx := by
  cases run with
  | mk _ _ effect _ => exact effect.pc

theorem SumRun.pc (run : SumRun ctx (l.scratch v) v.blobs.size i p s tr t) : t.pc = PointAdd.link ctx p := by
  cases run with
  | mk _ _ effect _ => exact effect.pc

#print axioms MultiplyAt.site
#print axioms AddAt.site
#print axioms MulRun.pc
#print axioms SumRun.pc
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront
