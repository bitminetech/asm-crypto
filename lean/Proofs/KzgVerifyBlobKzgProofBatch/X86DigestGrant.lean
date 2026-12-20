import Proofs.KzgVerifyBlobKzgProofBatch.X86DigestMemory
import Proofs.KzgVerifyBlobKzgProofBatch.CallerDigest

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.Kzg.FrFromDigest.X86_64
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrSub (modulus)
open Crypto.X86_64.FieldReplay (loaded)

structure DigestAccess (base : Address) (cpu : Cpu) (authority : Authority) : Prop where
  code : loaded Crypto.Kzg.FrFromDigest.x86Instructions base cpu
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  calleeValid : (multiplyCodeRegion base).Valid
  radixValid : (radixRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackRadix : (wideStack cpu).Disjoint (radixRegion base)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackCode : (wideStack cpu).Disjoint (codeRegion base)
  stackCallee : (wideStack cpu).Disjoint (multiplyCodeRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCallee : (outputRegion cpu).Disjoint (multiplyCodeRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  codeRights : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readRadix : ∀ p, (radixRegion base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  radixImage : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (multiplyBase base)) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (multiplyBase base) 32 = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

def grant (d : Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (h : RandomArgs.Start true (l.scratch v) v.blobs.size ctx.profile ctx.base ctx.adx ctx.auth s)
    (g : DigestAccess (Reduction.target ctx) (Reduction.entry ctx s) ctx.auth) :
    Reduction.Site ctx (l.scratch v) v.blobs.size s := by
  obtain ⟨_,pos,_,src,dst,_,_,alive⟩ := h.enter
  have ip : (Reduction.entry ctx s).regs.get .rdi = (Transcript.digest (l.scratch v) v.blobs.size).base := src
  have op : (Reduction.entry ctx s).regs.get .rsi = (Transcript.randomSlot (l.scratch v)).base := dst
  have input : inputRegion (Reduction.entry ctx s) = Transcript.digest (l.scratch v) v.blobs.size :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ip
  have output : outputRegion (Reduction.entry ctx s) = Transcript.randomSlot (l.scratch v) :=
    congrArg (fun p => (⟨p,32⟩ : Region)) op
  have stack := reduceStack d h
  have depth : 136 ≤ (frame entry).depth := by change 136 ≤ 3688;decide
  have len : 144 ≤ 136 + (frame entry).link := by change 144 ≤ 136 + 8;decide
  have eq : wideStack (Reduction.entry ctx s) =
      (⟨(frame entry).child - 136#64,144⟩ : Region) := by
    change (⟨(Reduction.entry ctx s).regs.get .rsp - 136#64,144⟩ : Region) = _
    rw [stack]
  have safe : (wideStack (Reduction.entry ctx s)).Valid := eq.symm ▸ Caller.wideValid space.room depth len
  have away : (wideStack (Reduction.entry ctx s)).Disjoint (l.scratch v) := eq.symm ▸ space.window depth len
  have inp := Caller.digestSlot (l := l) (v := v) valid.ready
  have out := Caller.randomSlot (l := l) (v := v) valid.ready
  have inValid : (inputRegion (Reduction.entry ctx s)).Valid := input.symm ▸ inp.valid
  have outValid : (outputRegion (Reduction.entry ctx s)).Valid := output.symm ▸ out.valid
  have outAlign : (outputRegion (Reduction.entry ctx s)).base.toNat % 8 = 0 := output.symm ▸ out.aligned
  have stackIn : (wideStack (Reduction.entry ctx s)).Disjoint (inputRegion (Reduction.entry ctx s)) := by
    rw [input]
    exact fun q hit => away q ⟨hit.1,inp.inside q hit.2⟩
  have stackOut : (wideStack (Reduction.entry ctx s)).Disjoint (outputRegion (Reduction.entry ctx s)) := by
    rw [output]
    exact fun q hit => away q ⟨hit.1,out.inside q hit.2⟩
  have different : (outputRegion (Reduction.entry ctx s)).Disjoint (inputRegion (Reduction.entry ctx s)) := by
    rw [output,input]
    exact Caller.random_digest valid.ready
  exact ⟨h,⟨⟨(Reduction.entry ctx s), ctx.auth, pos, alive,
    g.code, g.multiplyImage, g.stackAlign, g.radixAlign,
    outAlign, g.constantsAlign, safe, g.codeValid,
    g.calleeValid, inValid, g.radixValid, outValid,
    g.constantsValid, stackIn, different, g.stackRadix,
    stackOut, g.stackConstants, g.stackCode, g.stackCallee,
    g.outputCode, g.outputCallee, g.outputConstants, g.codeRights,
    g.calleeRights, g.outputRadix, g.readInput, g.readRadix,
    g.readConstants, g.readStack, g.writeStack, g.writeOutput,
    g.returnCanonical, g.radixImage, g.modulusImage, g.inverseImage⟩,rfl⟩,rfl,reduceAway d h space⟩

#print axioms grant
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
