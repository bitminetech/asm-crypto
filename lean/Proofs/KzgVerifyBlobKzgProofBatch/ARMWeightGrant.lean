import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightActual

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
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
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

open Crypto.Kzg.FrMul.ARM64
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

open Weights (Bounds Invariant)

structure MulAccess (r : Region) (base : Address) (s : State) : Prop where
  align : s.spAligned = true
  link : (s.readReg64 .lr).toNat % 4 = 0
  code : (Crypto.Kzg.FrMul.ARM64.program base).CodeLoaded s.mem
  extent : (programRegion base).Valid
  codeAway : r.Disjoint (programRegion base)
  poolAway : r.Disjoint (modulusRegion base)
  pool : Readable (modulusRegion base) s.mem
  poolAligned : (modulusRegion base).base.toNat % 8 = 0
  constants : readLimbs s.mem (modulusRegion base).base = modulusWords
  inverse : s.mem.read64 ((modulusRegion base).base + 32#64) = BitVec.ofNat 64 negInverse
  read : ∀ q, r.Contains q → s.mem.canRead q 1 = true
  write : ∀ q, r.Contains q → s.mem.canWrite q 1 = true

variable {base : Address} {r : Region}

def MulAccess.invoke (u : MulAccess r base s) (b : Bounds r (leftRegion s) (rightRegion s) (resultRegion s) s.mem)
    (pos : s.pc = base) (alive : s.status = .Running) :
    Invocation base := by
  have fst := fun q (hit : (leftRegion s).Contains q) => b.inside q (.inl hit)
  have snd := fun q (hit : (rightRegion s).Contains q) => b.inside q (.inr (.inl hit))
  have dst := fun q (hit : (resultRegion s).Contains q) => b.inside q (.inr (.inr hit))
  exact ⟨s,pos,alive,u.code,u.extent,u.align,u.link,b.zAlign,b.xAlign,b.yAlign,u.poolAligned,
    ⟨b.one,fun q h => u.read q (fst q h)⟩,⟨b.two,fun q h => u.read q (snd q h)⟩,
    u.pool,u.constants,u.inverse,b.three,fun q h => u.codeAway q ⟨dst q h.1,h.2⟩,
    fun q h => u.poolAway q ⟨dst q h.1,h.2⟩,fun q h => u.write q (dst q h),
    b.first,b.second,b.canonical⟩

def grant (h : WeightArgs.Start p (l.scratch v) v.blobs.size i ctx.profile ctx.base s)
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (values : Invariant p v (l.scratch v) s.mem a i)
    (u : MulAccess (l.scratch v) (target ctx p) (entry ctx p s)) :
    Site ctx (l.scratch v) v.blobs.size i p s := by
  exact ⟨h,u.invoke (actual h valid lt values) h.enter.2.1 h.enter.2.2.2.2.2.2.2.2,rfl⟩

#print axioms MulAccess.invoke
#print axioms grant
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
