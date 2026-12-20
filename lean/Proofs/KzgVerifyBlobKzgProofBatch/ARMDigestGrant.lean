import Proofs.KzgVerifyBlobKzgProofBatch.ARMDigestMemory
import Proofs.KzgVerifyBlobKzgProofBatch.CallerDigest

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}
open Crypto.Kzg.FrFromDigest.ARM64
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)

structure DigestAccess (base : Address) (cpu : State) : Prop where
  image : (codeImage base).CodeLoaded cpu.mem
  multiplyImage : (Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)).CodeLoaded cpu.mem
  stackAligned : cpu.spAligned = true
  savedAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  localAligned : locals cpu &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  radixAligned : (radixRegion base).base.toNat % 8 = 0
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  radixValid : (radixRegion base).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackRadix : (stackRegion cpu).Disjoint (radixRegion base)
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  stackMultiply : (stackRegion cpu).Disjoint (multiplyRegion base)
  stackConstants : (stackRegion cpu).Disjoint (constantsRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputMultiply : (outputRegion cpu).Disjoint (multiplyRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readRadix : ∀ p, (radixRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  radixMatch : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  constantsMatch : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse

def grant (d : Current l v entry s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (h : RandomArgs.Start true (l.scratch v) v.blobs.size ctx.profile ctx.base s)
    (g : DigestAccess (Reduction.target ctx) (Reduction.entry ctx s)) :
    Reduction.Site ctx (l.scratch v) v.blobs.size s := by
  obtain ⟨_,pos,_,src,dst,_,_,alive⟩ := h.enter
  have ip : (Reduction.entry ctx s).readReg64 .x0 = (Transcript.digest (l.scratch v) v.blobs.size).base := src
  have op : (Reduction.entry ctx s).readReg64 .x1 = (Transcript.randomSlot (l.scratch v)).base := dst
  have input : inputRegion (Reduction.entry ctx s) = Transcript.digest (l.scratch v) v.blobs.size :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ip
  have output : outputRegion (Reduction.entry ctx s) = Transcript.randomSlot (l.scratch v) :=
    congrArg (fun p => (⟨p,32⟩ : Region)) op
  have stack := reduceStack d h
  have depth : 128 ≤ (frame entry).depth := by change 128 ≤ 3856;decide
  have len : 128 ≤ 128 + (frame entry).link := by change 128 ≤ 128 + 0;decide
  have eq : stackRegion (Reduction.entry ctx s) =
      (⟨(frame entry).child - 128#64,128⟩ : Region) := by
    change (⟨(Reduction.entry ctx s).sp - 128#64,128⟩ : Region) = _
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
  exact ⟨h,⟨alive, pos, g.image, g.multiplyImage,
    g.stackAligned, g.savedAligned, g.localAligned, g.returnAligned,
    g.radixAligned, outAlign, g.constantAligned, g.codeValid,
    safe, inValid, g.radixValid, outValid,
    g.multiplyValid, g.constantsValid, stackIn, different,
    g.stackRadix, stackOut, g.stackCode, g.stackMultiply,
    g.stackConstants, g.outputCode, g.outputMultiply, g.outputConstants,
    g.outputRadix, g.readInput, g.readRadix, g.readConstants,
    g.readStack, g.writeStack, g.writeOutput, g.radixMatch,
    g.constantsMatch, g.inverseMatch⟩,reduceAway d h space⟩

#print axioms grant
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
