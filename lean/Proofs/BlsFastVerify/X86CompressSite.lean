import Proofs.BlsFastVerify.X86Transition

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsG1Compress.X86_64

local instance FastVerifyInvocationBaselineProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.X86_64 (readLimbs)

structure FastVerifySite (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  stackAlign : (stack cpu).toNat % 16 = 8
  validCode : ∀ i, (imageRegion base cpu i).Valid
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬imageMember base cpu p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬constantsMember base cpu p
  loaded : ∀ i : Image, loaded i.bytes (i.address base (affineEntry cpu)) cpu
  codeRights : ∀ i : Image, CodeAuthority i.bytes (i.address base (affineEntry cpu)) authority
  childCanonical : ∀ child : Callee, canonical (child.base base) = true
  readInput : CanRead (input cpu) authority
  readOutput : CanRead (output cpu) authority
  writeOutput : CanWrite (output cpu) authority
  readFrame : CanRead (frame cpu) authority
  writeFrame : CanWrite (frame cpu) authority
  readReturn : CanRead (incoming cpu) authority
  readConstants : ∀ p, constantsMember base cpu p → canonical p = true ∧ authority.readable p
  affineConstants : AffineConstants base cpu
  signValid : (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).Valid
  signAligned : (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).base.toNat % 8 = 0
  signModulus : readLimbs cpu.mem (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).base = Crypto.BlsFpNeg.modulusWords

end Crypto.BlsG1Compress.X86_64

namespace Crypto.BlsG1Compress.X86_64.ADX

local instance FastVerifyInvocationADXProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨true⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.X86_64 (readLimbs)

structure FastVerifySite (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  stackAlign : (stack cpu).toNat % 16 = 8
  validCode : ∀ i, (imageRegion base cpu i).Valid
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬imageMember base cpu p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬constantsMember base cpu p
  loaded : ∀ i : Image, loaded i.bytes (i.address base (affineEntry cpu)) cpu
  codeRights : ∀ i : Image, CodeAuthority i.bytes (i.address base (affineEntry cpu)) authority
  childCanonical : ∀ child : Callee, canonical (child.base base) = true
  readInput : CanRead (input cpu) authority
  readOutput : CanRead (output cpu) authority
  writeOutput : CanWrite (output cpu) authority
  readFrame : CanRead (frame cpu) authority
  writeFrame : CanWrite (frame cpu) authority
  readReturn : CanRead (incoming cpu) authority
  readConstants : ∀ p, constantsMember base cpu p → canonical p = true ∧ authority.readable p
  affineConstants : AffineConstants base cpu
  signValid : (Crypto.BlsFpSignBit.X86_64.ADX.constantsRegion (Callee.signBit.base base)).Valid
  signAligned : (Crypto.BlsFpSignBit.X86_64.ADX.constantsRegion (Callee.signBit.base base)).base.toNat % 8 = 0
  signModulus : readLimbs cpu.mem (Crypto.BlsFpSignBit.X86_64.ADX.constantsRegion (Callee.signBit.base base)).base = Crypto.BlsFpNeg.modulusWords

end Crypto.BlsG1Compress.X86_64.ADX

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open X86
open Crypto.X86_64 (byteView)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : Cpu} {base : Val} {k : Stack} {fast : Bool}

def ToEncode.caller {auth : Crypto.Baseline.Authority}
    (h : ToEncode l msg base fast a s t)
    (p : Entry l msg dst base fast auth a)
    (site : BlsG1Compress.X86_64.FastVerifySite (CallSite.compress.target fast base) auth t) :
    BlsG1Compress.X86_64.Caller (CallSite.compress.target fast base) := by
  have land := h.sent.landed
  have i : BlsG1Compress.X86_64.input t = point (stack a) :=
    congrArg (fun q => (⟨q,144⟩ : Region)) land.actual.1
  have o : BlsG1Compress.X86_64.output t = encoded (stack a) :=
    congrArg (fun q => (⟨q,48⟩ : Region)) land.actual.2
  have frameEq : BlsG1Compress.X86_64.frame t = HMACSHA256.stackRegion (stack a).child 1384 := by
    rw [← land.sp]
    rfl
  have v := p.inputs
  have fits : 1384 ≤ (stack a).depth := by change 1384 ≤ 3768; decide
  have inside := Stack.child_local v.room fits
  have low : 1384 ≤ (t.regs.get .rsp).toNat := by
    rw [land.sp]
    exact fits.trans (Stack.available v.room)
  have validI : (BlsG1Compress.X86_64.input t).Valid := by rw [i]; exact v.point_valid
  have validO : (BlsG1Compress.X86_64.output t).Valid := by rw [o]; exact v.encoded_valid
  have alignI : (BlsG1Compress.X86_64.input t).base.toNat % 8 = 0 := by rw [i]; exact v.aligned
  have alignO : (BlsG1Compress.X86_64.output t).base.toNat % 8 = 0 := by rw [o]; exact v.core_valid.keyAligned
  have link : BlsG1Compress.X86_64.incoming t = (stack a).returnSlot := by
    change (⟨t.regs.get .rsp,8⟩ : Region) = _
    rw [land.sp]
    rfl
  exact {
    cpu := t
    authority := auth
    atEntry := land.pc
    live := land.live
    stackAlign := site.stackAlign
    alignedInput := alignI
    alignedOutput := alignO
    stackAvailable := low
    validInput := validI
    validOutput := validO
    validReturn := by rw [link]; exact BlsVerify.Stack_link_valid v.room
    validCode := site.validCode
    inputOutput := by rw [i,o]; exact v.point_encoded
    stackInput := by rw [frameEq,i]; exact fun q hit => inside q ⟨hit.1,v.temps_local q (point_inside _ q hit.2)⟩
    stackOutput := by rw [frameEq,o]; exact fun q hit => inside q ⟨hit.1,v.encoded_local q hit.2⟩
    returnOutput := by rw [link,o]; exact fun q hit => Stack.link_local v.room q ⟨hit.1,v.encoded_local q hit.2⟩
    noCodeWrite := site.noCodeWrite
    noConstantWrite := site.noConstantWrite
    loaded := site.loaded
    codeRights := site.codeRights
    returnCanonical := by
      change X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
      rw [land.link]
      exact (p.code.code 73 (by cases fast <;> decide +kernel)).1
    childCanonical := site.childCanonical
    readInput := site.readInput
    readOutput := site.readOutput
    writeOutput := site.writeOutput
    readFrame := site.readFrame
    writeFrame := site.writeFrame
    readReturn := site.readReturn
    readConstants := site.readConstants
    canonical := by rw [land.pointEq]; exact h.valid
    affineConstants := site.affineConstants
    signValid := site.signValid
    signAligned := site.signAligned
    signModulus := site.signModulus }

theorem ToEncode.caller_cpu {auth : Crypto.Baseline.Authority}
    (h : ToEncode l msg base fast a s t)
    (p : Entry l msg dst base fast auth a)
    (site : BlsG1Compress.X86_64.FastVerifySite (CallSite.compress.target fast base) auth t) :
    (h.caller p site).cpu = t := rfl

def ToEncode.callerADX {auth : Crypto.Baseline.Authority}
    (h : ToEncode l msg base fast a s t)
    (p : Entry l msg dst base fast auth a)
    (site : BlsG1Compress.X86_64.ADX.FastVerifySite (CallSite.compress.target fast base) auth t) :
    BlsG1Compress.X86_64.ADX.Caller (CallSite.compress.target fast base) := by
  have land := h.sent.landed
  have i : BlsG1Compress.X86_64.ADX.input t = point (stack a) :=
    congrArg (fun q => (⟨q,144⟩ : Region)) land.actual.1
  have o : BlsG1Compress.X86_64.ADX.output t = encoded (stack a) :=
    congrArg (fun q => (⟨q,48⟩ : Region)) land.actual.2
  have frameEq : BlsG1Compress.X86_64.ADX.frame t = HMACSHA256.stackRegion (stack a).child 1384 := by
    rw [← land.sp]
    rfl
  have v := p.inputs
  have fits : 1384 ≤ (stack a).depth := by change 1384 ≤ 3768; decide
  have inside := Stack.child_local v.room fits
  have low : 1384 ≤ (t.regs.get .rsp).toNat := by
    rw [land.sp]
    exact fits.trans (Stack.available v.room)
  have validI : (BlsG1Compress.X86_64.ADX.input t).Valid := by rw [i]; exact v.point_valid
  have validO : (BlsG1Compress.X86_64.ADX.output t).Valid := by rw [o]; exact v.encoded_valid
  have alignI : (BlsG1Compress.X86_64.ADX.input t).base.toNat % 8 = 0 := by rw [i]; exact v.aligned
  have alignO : (BlsG1Compress.X86_64.ADX.output t).base.toNat % 8 = 0 := by rw [o]; exact v.core_valid.keyAligned
  have link : BlsG1Compress.X86_64.ADX.incoming t = (stack a).returnSlot := by
    change (⟨t.regs.get .rsp,8⟩ : Region) = _
    rw [land.sp]
    rfl
  exact {
    cpu := t
    authority := auth
    atEntry := land.pc
    live := land.live
    stackAlign := site.stackAlign
    alignedInput := alignI
    alignedOutput := alignO
    stackAvailable := low
    validInput := validI
    validOutput := validO
    validReturn := by rw [link]; exact BlsVerify.Stack_link_valid v.room
    validCode := site.validCode
    inputOutput := by rw [i,o]; exact v.point_encoded
    stackInput := by rw [frameEq,i]; exact fun q hit => inside q ⟨hit.1,v.temps_local q (point_inside _ q hit.2)⟩
    stackOutput := by rw [frameEq,o]; exact fun q hit => inside q ⟨hit.1,v.encoded_local q hit.2⟩
    returnOutput := by rw [link,o]; exact fun q hit => Stack.link_local v.room q ⟨hit.1,v.encoded_local q hit.2⟩
    noCodeWrite := site.noCodeWrite
    noConstantWrite := site.noConstantWrite
    loaded := site.loaded
    codeRights := site.codeRights
    returnCanonical := by
      change X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
      rw [land.link]
      exact (p.code.code 73 (by cases fast <;> decide +kernel)).1
    childCanonical := site.childCanonical
    readInput := site.readInput
    readOutput := site.readOutput
    writeOutput := site.writeOutput
    readFrame := site.readFrame
    writeFrame := site.writeFrame
    readReturn := site.readReturn
    readConstants := site.readConstants
    canonical := by rw [land.pointEqADX]; exact h.valid
    affineConstants := site.affineConstants
    signValid := site.signValid
    signAligned := site.signAligned
    signModulus := site.signModulus }

theorem ToEncode.callerADX_cpu {auth : Crypto.Baseline.Authority}
    (h : ToEncode l msg base fast a s t)
    (p : Entry l msg dst base fast auth a)
    (site : BlsG1Compress.X86_64.ADX.FastVerifySite (CallSite.compress.target fast base) auth t) :
    (h.callerADX p site).cpu = t := rfl

#print axioms ToEncode.caller_cpu
#print axioms ToEncode.callerADX_cpu

end Crypto.BlsFastVerify.X86_64.Stages
