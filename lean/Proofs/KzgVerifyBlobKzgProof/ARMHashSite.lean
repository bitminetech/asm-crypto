import Proofs.KzgVerifyBlobKzgProof.ARMHashSerial
import Proofs.KzgVerifyBlobKzgProof.HashBuffers

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.VerifyBlobKzgProof (Layout Input Space Workspace Data HashBuffers reads writes)

def sharedFixed (image : Image) (base : Word) (cpu : State) (r : Region) : Prop :=
  r ∈ sharedRegions image base cpu ∧ r ≠ blobRegion cpu ∧ r ≠ commitmentRegion cpu ∧ r ≠ capacityRegion cpu

structure BlobVerifierSite (image : Image) (base : Word) (cpu : State) : Prop where
  fixedValid : ∀ r, sharedFixed image base cpu r → r.Valid
  fixedApart : ∀ w ∈ exclusiveRegions cpu, ∀ r, sharedFixed image base cpu r → w.Disjoint r
  baseAligned : base.toNat % 16 = 0
  stackAligned : cpu.sp.toNat % 16 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  readable : ∀ p, (scope image base cpu).protected p → cpu.mem.canRead p 1 = true
  write : ∀ p, (scope image base cpu).exclusive p → cpu.mem.canWrite p 1 = true
  load : ∀ r, (text image base r).CodeLoaded cpu.mem
  domainLow : cpu.mem.read64 (domainRegion base).base = 0x4556424f4c425346#64
  domainHigh : cpu.mem.read64 ((domainRegion base).base + 8#64) = 0x5f31565f59464952#64
  radix : (readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.radixRegion (address image base .digest)).base).value =
    Crypto.Kzg.FrFromDigest.radixSquared
  modulus : readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.constantsRegion (address image base .digest)).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : cpu.mem.read64 ((Crypto.Kzg.FrFromDigest.ARM64.constantsRegion
    (address image base .digest)).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

structure HashArgs (l : Layout) (k : Stack) (cpu : State) : Prop where
  stack : cpu.sp = k.child
  blob : cpu.readReg64 .x0 = l.blob
  key : cpu.readReg64 .x1 = l.commitment
  temp : cpu.readReg64 .x2 = l.temp.base
  output : cpu.readReg64 .x3 = l.worker.z

variable {image : Image} {base : Word} {cpu : State} {l : Layout} {k : Stack} {v : Input}


variable (h : HashArgs l k cpu)

include h in
theorem HashArgs.frame : frame cpu = stackRegion k.child 512 := by
  unfold Crypto.Kzg.Challenge.ARM64.frame
  rw [h.stack]

include h in
theorem HashArgs.source : blobRegion cpu = l.source .blob := by
  unfold blobRegion
  rw [h.blob]
  rfl

include h in
theorem HashArgs.commit : commitmentRegion cpu = l.source .commitment := by
  unfold commitmentRegion
  rw [h.key]
  rfl

include h in
theorem HashArgs.result : resultRegion cpu = l.worker.slot .z := by
  rw [VerifyImpl.Layout.at_slot]
  unfold resultRegion
  rw [h.output]
  rfl

include h in
theorem HashArgs.work : workRegion cpu = l.hashWork := by
  unfold workRegion scratchData
  rw [h.temp]
  rfl

include h in
theorem HashArgs.header : capacityRegion cpu = l.hashHeader := by
  unfold capacityRegion
  rw [h.temp]
  simp only [Layout.hashHeader,Crypto.HMACSHA256.regionSlice,BitVec.add_zero]

include h in
theorem HashArgs.writes (r : Region) (hr : r ∈ exclusiveRegions cpu) : writes l k 512 r := by
  simpa only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false,h.result,h.work,h.frame] using hr

include h in
theorem HashArgs.reads (r : Region) (hr : r ∈ sharedRegions image base cpu) :
    reads l r ∨ sharedFixed image base cpu r := by
  by_cases b : r = blobRegion cpu
  · exact .inl (.inl (b.trans h.source))
  by_cases c : r = commitmentRegion cpu
  · exact .inl (.inr (.inl (c.trans h.commit)))
  by_cases a : r = capacityRegion cpu
  · exact .inl (.inr (.inr (a.trans h.header)))
  exact .inr ⟨hr,b,c,a⟩

#print axioms HashArgs.frame
#print axioms HashArgs.source
#print axioms HashArgs.commit
#print axioms HashArgs.result
#print axioms HashArgs.work
#print axioms HashArgs.header
#print axioms HashArgs.writes
#print axioms HashArgs.reads

end Crypto.Kzg.Challenge.ARM64
