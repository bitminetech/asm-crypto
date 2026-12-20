import Proofs.KzgVerifyBlobKzgProof.RISCVHashSerial
import Proofs.KzgVerifyBlobKzgProof.HashBuffers

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (Addr CPU callerImage)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions ShaCode)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants)
open Crypto.Keccak256 (byteLength)
open EthLib.Cryptography.Kzg (Blob Bytes48)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.VerifyBlobKzgProof (Layout Input Space Workspace Data HashBuffers reads writes)

def sharedFixed (image : Image) (base : Addr) (cpu : CPU) (r : Region) : Prop :=
  r ∈ sharedRegions image base cpu ∧ r ≠ blobRegion cpu ∧ r ≠ commitmentRegion cpu ∧ r ≠ capacityRegion cpu

structure BlobVerifierSite (image : Image) (base : Addr) (cpu : CPU) : Prop where
  fixedValid : ∀ r, sharedFixed image base cpu r → r.Valid
  fixedApart : ∀ w ∈ exclusiveRegions cpu, ∀ r, sharedFixed image base cpu r → w.Disjoint r
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  readable : ∀ p, (scope image base cpu).protected p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (scope image base cpu).exclusive p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scope image base cpu) cpu.mem
  wrapper : loaded image.chunks base cpu
  wrapperExecutable : cpu.mem.canExec base (byteLength image.chunks + 2) = true
  hash : ShaCode (hashTarget image base) cpu.mem
  domainLow : cpu.mem.read64 (domainRegion base).base = 0x4556424f4c425346#64
  domainHigh : cpu.mem.read64 ((domainRegion base).base + 8#64) = 0x5f31565f59464952#64
  digestImage : Digest.Loaded (digestBase image base) cpu
  digestAlign : (digestBase image base).toNat % 2 = 0
  multiplyAlign : (Crypto.Kzg.FrFromDigest.RISCV64.multiplyBase (digestBase image base)).toNat % 2 = 0
  radixAlign : (Crypto.Kzg.FrFromDigest.RISCV64.radixRegion (digestBase image base)).base.toNat % 8 = 0
  constantsAlign : (Crypto.Kzg.FrFromDigest.RISCV64.constantRegion (digestBase image base)).base.toNat % 8 = 0

structure HashArgs (l : Layout) (k : Stack) (cpu : CPU) : Prop where
  stack : cpu.reg 2#5 = k.child
  blob : cpu.reg 10#5 = l.blob
  key : cpu.reg 11#5 = l.commitment
  temp : cpu.reg 12#5 = l.temp.base
  output : cpu.reg 13#5 = l.worker.z

variable {image : Image} {base : Addr} {cpu : CPU} {l : Layout} {k : Stack} {v : Input}


variable (h : HashArgs l k cpu)

include h in
theorem HashArgs.frame : ownedStack cpu = stackRegion k.child 592 := by
  unfold ownedStack
  rw [h.stack]
  rfl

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
theorem HashArgs.writes (r : Region) (hr : r ∈ exclusiveRegions cpu) : writes l k 592 r := by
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

end Crypto.Kzg.Challenge.RISCV64
