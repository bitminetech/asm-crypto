import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDigestMemory
import Proofs.KzgVerifyBlobKzgProofBatch.CallerDigest

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.Kzg.FrFromDigest.RISCV64
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)

structure DigestAccess (base : Address) (cpu : CPU) : Prop where
  image : ∀ i : Image, loaded i.bytes (i.address base) cpu
  imageValid : ∀ i : Image, (imageRegion base i).Valid
  executable : ∀ i : Image, cpu.mem.canExec (i.address base) (byteLength i.bytes + 2) = true
  codeAlign : base.toNat % 2 = 0
  multiplyAlign : (multiplyBase base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  constantAlign : (constantRegion base).base.toNat % 8 = 0
  radixValid : (radixRegion base).Valid
  constantValid : (constantRegion base).Valid
  stackRadix : (stackRegion cpu).Disjoint (radixRegion base)
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readRadix : ∀ p, (radixRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  radix : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  constants : readLimbs cpu.mem (constantRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

noncomputable def grant (d : Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (h : RandomArgs.Start true (l.scratch v) v.blobs.size ctx.profile ctx.base s)
    (g : DigestAccess (Reduction.target ctx) (Crypto.BlsFp6Mul.RISCV64.view (scope (Reduction.target ctx) (Reduction.entry ctx s)) (Reduction.entry ctx s))) :
    Reduction.Site ctx (l.scratch v) v.blobs.size s := by
  obtain ⟨_,pos,_,src,dst,_,_⟩ := h.enter
  have ip : (Reduction.entry ctx s).reg 10 = (Transcript.digest (l.scratch v) v.blobs.size).base := src
  have op : (Reduction.entry ctx s).reg 11 = (Transcript.randomSlot (l.scratch v)).base := dst
  have input : inputRegion (Reduction.entry ctx s) = Transcript.digest (l.scratch v) v.blobs.size :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ip
  have output : outputRegion (Reduction.entry ctx s) = Transcript.randomSlot (l.scratch v) :=
    congrArg (fun p => (⟨p,32⟩ : Region)) op
  have stack := reduceStack d h
  have depth : 224 ≤ (frame entry).depth := by change 224 ≤ 3904;decide
  have len : 224 ≤ 224 + (frame entry).link := by change 224 ≤ 224 + 0;decide
  have eq : stackRegion (Reduction.entry ctx s) =
      (⟨(frame entry).child - 224#64,224⟩ : Region) := by
    change (⟨(Reduction.entry ctx s).reg 2 - 224#64,224⟩ : Region) = _
    rw [stack]
  have safe : (stackRegion (Reduction.entry ctx s)).Valid := eq.symm ▸ Caller.wideValid space.room depth len
  have away : (stackRegion (Reduction.entry ctx s)).Disjoint (l.scratch v) := eq.symm ▸ space.window depth len
  have inp := Caller.digestSlot (l := l) (v := v) valid.ready
  have out := Caller.randomSlot (l := l) (v := v) valid.ready
  have inValid : (inputRegion (Reduction.entry ctx s)).Valid := input.symm ▸ inp.valid
  have outValid : (outputRegion (Reduction.entry ctx s)).Valid := output.symm ▸ out.valid
  have outAlign : (outputRegion (Reduction.entry ctx s)).base.toNat % 8 = 0 := output.symm ▸ out.aligned
  have stackIn : (stackRegion (Reduction.entry ctx s)).Disjoint (inputRegion (Reduction.entry ctx s)) := by
    rw [input]
    exact fun q hit => away q ⟨hit.1,inp.inside q hit.2⟩
  have stackOut : (stackRegion (Reduction.entry ctx s)).Disjoint (outputRegion (Reduction.entry ctx s)) := by
    rw [output]
    exact fun q hit => away q ⟨hit.1,out.inside q hit.2⟩
  have different : (outputRegion (Reduction.entry ctx s)).Disjoint (inputRegion (Reduction.entry ctx s)) := by
    rw [output,input]
    exact Caller.random_digest valid.ready
  have room : 224 ≤ ((Reduction.entry ctx s).reg 2).toNat := by
    rw [stack]
    exact Nat.le_trans depth (Crypto.BlsMillerLoop.Stack.available space.room)
  exact ⟨h,⟨⟨(Crypto.BlsFp6Mul.RISCV64.view (scope (Reduction.target ctx) (Reduction.entry ctx s)) (Reduction.entry ctx s)), pos, g.image, g.imageValid,
    g.executable, g.codeAlign, g.multiplyAlign, g.stackAlign,
    g.returnAlign, g.radixAlign, outAlign, g.constantAlign,
    room, safe, inValid, g.radixValid,
    outValid, g.constantValid, stackIn, different,
    g.stackRadix, stackOut, g.scopeSeparated, g.readInput,
    g.readRadix, g.readConstants, g.readStack, g.writeStack,
    g.writeOutput, g.radix, g.constants, g.inverse⟩,rfl⟩,reduceAway d h space⟩

#print axioms grant
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
