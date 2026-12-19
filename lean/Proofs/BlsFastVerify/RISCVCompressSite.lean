import Proofs.BlsFastVerify.RISCVTransition

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard RAMWindow ChunkCodePlacement)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

structure FastVerifySite (base : Addr) (cpu : CPU) : Prop where
  inputRAM : RAMWindow (input cpu).base (input cpu).bytes
  outputRAM : RAMWindow (output cpu).base (output cpu).bytes
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  stackRAM : RAMWindow (frame cpu).base 1600
  disjoint : (input cpu).Disjoint (output cpu)
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬codeMember base cpu p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬constantsMember base cpu p
  validCode : ∀ i, (codeArea base cpu i).Valid
  loaded : ∀ i : Image, Loaded i.bytes (i.address base cpu) cpu.mem
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base cpu) cpu.mem
  codeAligned : ∀ i : Image, (i.address base cpu).toNat % 2 = 0
  readInput : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (output cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantsMember base cpu p → cpu.mem.canRead p 1 = true
  affineConstants : AffineConstants base cpu
  signWindow : Window (signLiteral base)
  signModulus : readLimbs cpu.mem (signLiteral base).base = Crypto.BlsFpNeg.modulusWords
  signInverse : cpu.mem.read64 ((signLiteral base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsG1Compress.RISCV64

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

def ToEncode.caller
    (h : ToEncode l msg base a s t)
    (p : Entry l msg dst base a)
    (site : BlsG1Compress.RISCV64.FastVerifySite (base + BitVec.ofInt 64 CallSite.compress.delta) t) :
    BlsG1Compress.RISCV64.Caller (base + BitVec.ofInt 64 CallSite.compress.delta) := by
  have land := h.sent.landed
  have i : BlsG1Compress.RISCV64.input t = point (stack a) :=
    congrArg (fun q => (⟨q,144⟩ : Region)) land.actual.1
  have o : BlsG1Compress.RISCV64.output t = encoded (stack a) :=
    congrArg (fun q => (⟨q,48⟩ : Region)) land.actual.2
  have frameEq : BlsG1Compress.RISCV64.frame t = HMACSHA256.stackRegion (stack a).child 1600 := by
    rw [← land.sp]
    rfl
  have v := p.inputs
  have fits : 1600 ≤ (stack a).depth := by change 1600 ≤ 4080; decide
  have inside := Stack.child_local v.room fits
  have low : 1600 ≤ (t.reg 2#5).toNat := by
    rw [land.sp]
    exact fits.trans (Stack.available v.room)
  have validI : (BlsG1Compress.RISCV64.input t).Valid := by rw [i]; exact v.point_valid
  have validO : (BlsG1Compress.RISCV64.output t).Valid := by rw [o]; exact v.encoded_valid
  have alignI : (BlsG1Compress.RISCV64.input t).base.toNat % 8 = 0 := by rw [i]; exact v.aligned
  have alignO : (BlsG1Compress.RISCV64.output t).base.toNat % 8 = 0 := by rw [o]; exact v.core_valid.keyAligned
  exact {
    cpu := t
    atEntry := land.pc
    alignedReturn := site.alignedReturn
    alignedStack := site.alignedStack
    stackAvailable := low
    stackRAM := site.stackRAM
    inputWindow := ⟨validI,alignI,site.inputRAM⟩
    outputWindow := ⟨validO,alignO,site.outputRAM⟩
    disjoint := site.disjoint
    stackInput := by rw [frameEq,i]; exact fun q hit => inside q ⟨hit.1,v.temps_local q (point_inside _ q hit.2)⟩
    stackOutput := by rw [frameEq,o]; exact fun q hit => inside q ⟨hit.1,v.encoded_local q hit.2⟩
    noCodeWrite := site.noCodeWrite
    noConstantWrite := site.noConstantWrite
    validCode := site.validCode
    loaded := site.loaded
    placement := site.placement
    codeAligned := site.codeAligned
    readInput := site.readInput
    readOutput := site.readOutput
    writeOutput := site.writeOutput
    readFrame := site.readFrame
    writeFrame := site.writeFrame
    readConstants := site.readConstants
    canonical := by rw [land.pointEq]; exact h.valid
    affineConstants := site.affineConstants
    signWindow := site.signWindow
    signModulus := site.signModulus
    signInverse := site.signInverse }

theorem ToEncode.caller_cpu
    (h : ToEncode l msg base a s t)
    (p : Entry l msg dst base a)
    (site : BlsG1Compress.RISCV64.FastVerifySite (base + BitVec.ofInt 64 CallSite.compress.delta) t) :
    (h.caller p site).cpu = t := rfl

#print axioms ToEncode.caller_cpu

end Crypto.BlsFastVerify.RISCV64.Stages
