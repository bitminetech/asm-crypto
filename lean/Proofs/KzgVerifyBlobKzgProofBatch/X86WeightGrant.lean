import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightActual

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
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
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

open Crypto.Kzg.FrMul.X86_64
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView)
open Crypto.Kzg.FrMul (pack)
open Crypto.ChaCha20.X86_64 (execute)

open Weights (Bounds Invariant)

structure MulAccess (r : Region) (base : Address) (auth : Authority) (s : Cpu) : Prop where
  stackAlign : (s.regs.get .rsp).toNat % 16 = 8
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  code : Crypto.Kzg.FrMul.X86_64.loaded base s
  extent : (codeRegion base).Valid
  exec : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ auth.executable p
  ro : ∀ p, auth.executable p → ¬auth.writable p
  stackPool : (scratchRegion s).Disjoint (poolRegion base)
  codeAway : r.Disjoint (codeRegion base)
  poolAway : r.Disjoint (poolRegion base)
  pool : Readable (poolRegion base) auth
  poolAligned : (poolRegion base).base.toNat % 8 = 0
  constants : pack (correctionConstants s base) = modulus
  inverse : constantWord s base 32 = BitVec.ofNat 64 negInverse
  read : ∀ q, r.Contains q → canonical q = true ∧ auth.readable q
  write : ∀ q, r.Contains q → canonical q = true ∧ auth.writable q
  stackRead : ∀ q, (scratchRegion s).Contains q → canonical q = true ∧ auth.readable q
  stackWrite : ∀ q, (scratchRegion s).Contains q → canonical q = true ∧ auth.writable q
  linkRead : ∀ q, (linkRegion s).Contains q → canonical q = true ∧ auth.readable q

variable {base : Address} {r : Region} {auth : Authority}

def MulAccess.invoke (u : MulAccess r base auth s) (b : Bounds r (leftRegion s) (rightRegion s) (resultRegion s) (Crypto.X86_64.byteView s.mem))
    (pos : s.rip = base) (alive : s.ms = none)
    (stack : (stackRegion s).Valid ∧ (stackRegion s).Disjoint r ∧
      (scratchRegion s).Valid ∧ (scratchRegion s).Disjoint r ∧
      (linkRegion s).Valid ∧ (linkRegion s).Disjoint r) :
    Invocation base := by
  have fst := fun q (hit : (leftRegion s).Contains q) => b.inside q (.inl hit)
  have snd := fun q (hit : (rightRegion s).Contains q) => b.inside q (.inr (.inl hit))
  have dst := fun q (hit : (resultRegion s).Contains q) => b.inside q (.inr (.inr hit))
  have valid := stack.1
  have away := stack.2.1
  have small := stack.2.2.1
  have free := stack.2.2.2.1
  have ret := stack.2.2.2.2.1
  have sep := stack.2.2.2.2.2
  refine ⟨s,auth,pos,alive,u.code,u.stackAlign,b.xAlign,b.yAlign,b.zAlign,u.poolAligned,
    u.extent,u.exec,u.ro,⟨b.one,fun q h => u.read q (fst q h)⟩,
    ⟨b.two,fun q h => u.read q (snd q h)⟩,u.pool,valid,fun q h => away q ⟨h.1,dst q h.2⟩,
    ⟨small,u.stackRead⟩,u.stackWrite,fun q h => free q ⟨h.1,fst q h.2⟩,
    fun q h => free q ⟨h.1,snd q h.2⟩,u.stackPool,⟨ret,u.linkRead⟩,b.three,
    fun q h => u.write q (dst q h),?_,u.link,u.constants,u.inverse,b.canonical⟩
  intro q h shared
  rcases shared with code | pool | link | left | right
  · exact u.codeAway q ⟨dst q h,code⟩
  · exact u.poolAway q ⟨dst q h,pool⟩
  · exact sep q ⟨link,dst q h⟩
  · exact b.first q ⟨h,left⟩
  · exact b.second q ⟨h,right⟩

def grant (h : WeightArgs.Start p (l.scratch v) v.blobs.size i ctx.profile ctx.base ctx.adx ctx.auth s)
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (d : Records.Current l v caller s) (space : Caller.Space l v (frame caller))
    (values : Invariant p v (l.scratch v) (Crypto.X86_64.byteView s.mem) a i)
    (u : MulAccess (l.scratch v) (target ctx p) ctx.auth (entry ctx p s)) :
    Site ctx (l.scratch v) v.blobs.size i p s := by
  have stack := stackSpace space (childStack h d)
  exact ⟨h,u.invoke (actual h valid lt values) h.enter.2.1 h.enter.2.2.2.2.2.2.2.2 stack,rfl,rfl,stack.2.2.2.1⟩

#print axioms MulAccess.invoke
#print axioms grant
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
