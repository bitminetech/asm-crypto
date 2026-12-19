import Proofs.BlsFastVerify.ARMTransition

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsG1Compress.ARM64

set_option maxRecDepth 20000

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

open Crypto.BlsG1Affine.ARM64 (constantMember)

structure FastVerifySite (base : Address) (cpu : State) : Prop where
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  validCode : ∀ i, (Image.area base i).Valid
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬poolMember base p
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  readInput : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (output cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, poolMember base p → cpu.mem.canRead p 1 = true
  affineConstants : AffineConstants base cpu
  signLiteralValid : (signLiteral base).Valid
  signLiteralAligned : (signLiteral base).base.toNat % 8 = 0
  signModulus : readWords cpu.mem (signLiteral base).base = Crypto.BlsFpNeg.modulusWords
  signInverse : cpu.mem.read64 ((signLiteral base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsG1Compress.ARM64

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Arm64 (State)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : State} {base : Address} {k : Stack}

def ToEncode.caller
    (h : ToEncode l msg base a s t)
    (p : Entry l msg dst base a)
    (site : BlsG1Compress.ARM64.FastVerifySite (base + BitVec.ofInt 64 CallSite.compress.delta) t) :
    BlsG1Compress.ARM64.Caller (base + BitVec.ofInt 64 CallSite.compress.delta) := by
  have land := h.sent.landed
  have i : BlsG1Compress.ARM64.input t = point (stack a) :=
    congrArg (fun q => (⟨q,144⟩ : Region)) land.actual.1
  have o : BlsG1Compress.ARM64.output t = encoded (stack a) :=
    congrArg (fun q => (⟨q,48⟩ : Region)) land.actual.2
  have frameEq : BlsG1Compress.ARM64.frame t = HMACSHA256.stackRegion (stack a).child 1488 := by
    rw [← land.sp]
    rfl
  have v := p.inputs
  have fits : 1488 ≤ (stack a).depth := by change 1488 ≤ 3968; decide
  have inside := Stack.child_local v.room fits
  have low : 1488 ≤ (t.sp).toNat := by
    rw [land.sp]
    exact fits.trans (Stack.available v.room)
  have validI : (BlsG1Compress.ARM64.input t).Valid := by rw [i]; exact v.point_valid
  have validO : (BlsG1Compress.ARM64.output t).Valid := by rw [o]; exact v.encoded_valid
  have alignI : (BlsG1Compress.ARM64.input t).base.toNat % 8 = 0 := by rw [i]; exact v.aligned
  have alignO : (BlsG1Compress.ARM64.output t).base.toNat % 8 = 0 := by rw [o]; exact v.core_valid.keyAligned
  exact {
    cpu := t
    atEntry := land.pc
    live := land.live
    alignedPC := site.alignedPC
    alignedSP := site.alignedSP
    alignedReturn := site.alignedReturn
    alignedInput := alignI
    alignedOutput := alignO
    stackAvailable := low
    validInput := validI
    validOutput := validO
    validCode := site.validCode
    apart := by rw [i,o]; exact v.point_encoded
    stackInput := by rw [frameEq,i]; exact fun q hit => inside q ⟨hit.2,v.temps_local q (point_inside _ q hit.1)⟩
    stackOutput := by rw [frameEq,o]; exact fun q hit => inside q ⟨hit.2,v.encoded_local q hit.1⟩
    noCodeWrite := site.noCodeWrite
    noConstantWrite := site.noConstantWrite
    loaded := site.loaded
    readInput := site.readInput
    readOutput := site.readOutput
    writeOutput := site.writeOutput
    readFrame := site.readFrame
    writeFrame := site.writeFrame
    readConstants := site.readConstants
    canonical := by rw [land.pointEq]; exact h.valid
    affineConstants := site.affineConstants
    signLiteralValid := site.signLiteralValid
    signLiteralAligned := site.signLiteralAligned
    signModulus := site.signModulus
    signInverse := site.signInverse }

theorem ToEncode.caller_cpu
    (h : ToEncode l msg base a s t)
    (p : Entry l msg dst base a)
    (site : BlsG1Compress.ARM64.FastVerifySite (base + BitVec.ofInt 64 CallSite.compress.delta) t) :
    (h.caller p site).cpu = t := rfl

#print axioms ToEncode.caller_cpu

end Crypto.BlsFastVerify.ARM64.Stages
