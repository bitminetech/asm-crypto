import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightActual

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

open Crypto.Kzg.FrMul.RISCV64
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (loaded execute)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrMul (riscvInstructions riscvModulusOffset riscvFetchSuffix)

open Weights (Bounds Invariant)

structure MulAccess (r : Region) (base : Address) (s : CPU) : Prop where
  stackAlign : (s.reg 2).toNat % 16 = 0
  link : (s.reg 1).toNat % 2 = 0
  code : loaded riscvInstructions base s
  extent : (codeRegion base).Valid
  align : base.toNat % 2 = 0
  exec : s.mem.canExec base (codeRegion base).bytes = true
  suffix : ∀ i : Fin 2, s.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec
  stackPool : (stackRegion s).Disjoint (constantRegion s)
  stackCode : (stackRegion s).Disjoint (codeRegion base)
  codeAway : r.Disjoint (codeRegion base)
  poolAway : r.Disjoint (constantRegion s)
  pool : (constantRegion s).Valid
  poolAligned : (constantRegion s).base.toNat % 8 = 0
  poolRead : ∀ p, (constantRegion s).Contains p → s.mem.canRead p 1 = true
  constants : readLimbs s.mem (poolAddress s) = modulusWords
  inverse : s.mem.read64 (poolAddress s + 32#64) = BitVec.ofNat 64 negInverse
  read : ∀ q, r.Contains q → s.mem.canRead q 1 = true
  write : ∀ q, r.Contains q → s.mem.canWrite q 1 = true
  stackRead : ∀ q, (stackRegion s).Contains q → s.mem.canRead q 1 = true
  stackWrite : ∀ q, (stackRegion s).Contains q → s.mem.canWrite q 1 = true

variable {base : Address} {r : Region}

def MulAccess.invoke (u : MulAccess r base s) (b : Bounds r (leftRegion s) (rightRegion s) (resultRegion s) s.mem)
    (pos : s.pc = base)
    (stack : (stackRegion s).Valid ∧ (stackRegion s).Disjoint r) :
    Invocation base := by
  have fst := fun q (hit : (leftRegion s).Contains q) => b.inside q (.inl hit)
  have snd := fun q (hit : (rightRegion s).Contains q) => b.inside q (.inr (.inl hit))
  have dst := fun q (hit : (resultRegion s).Contains q) => b.inside q (.inr (.inr hit))
  have one : (stackRegion s).Disjoint (leftRegion s) := fun q h => stack.2 q ⟨h.1,fst q h.2⟩
  have two : (stackRegion s).Disjoint (rightRegion s) := fun q h => stack.2 q ⟨h.1,snd q h.2⟩
  refine ⟨s,pos,u.code,u.extent,u.align,u.exec,
    ⟨stack.1,b.three,b.one,b.two,u.pool,fun q h => stack.2 q ⟨h.1,dst q h.2⟩,one,two,u.stackPool⟩,
    ?_,u.stackAlign,u.link,b.xAlign,b.yAlign,b.zAlign,u.poolAligned,
    fun q h => u.read q (fst q h),fun q h => u.read q (snd q h),u.poolRead,
    fun q h => u.write q (dst q h),u.stackRead,u.stackWrite,
    u.constants,u.inverse,u.suffix,b.canonical⟩
  intro q ex shared
  rcases shared with code | pool | left | right
  · exact ex.elim (fun h => u.codeAway q ⟨dst q h,code⟩) (fun h => u.stackCode q ⟨h,code⟩)
  · exact ex.elim (fun h => u.poolAway q ⟨dst q h,pool⟩) (fun h => u.stackPool q ⟨h,pool⟩)
  · exact ex.elim (fun h => b.first q ⟨h,left⟩) (fun h => one q ⟨h,left⟩)
  · exact ex.elim (fun h => b.second q ⟨h,right⟩) (fun h => two q ⟨h,right⟩)

def grant (h : WeightArgs.Start p (l.scratch v) v.blobs.size i ctx.profile ctx.base s)
    (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (d : Records.Current l v caller s) (space : Caller.Space l v (frame caller))
    (values : Invariant p v (l.scratch v) s.mem a i)
    (u : MulAccess (l.scratch v) (target ctx p) (entry ctx p s)) :
    Site ctx (l.scratch v) v.blobs.size i p s := by
  have stack := stackSpace space (childStack h d)
  exact ⟨h,u.invoke (actual h valid lt values) h.enter.2.1 stack,rfl,stack.2⟩

#print axioms MulAccess.invoke
#print axioms grant
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
