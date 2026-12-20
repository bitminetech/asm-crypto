import Proofs.KzgVerifyBlobKzgProof.X86HashSerial
import Proofs.KzgVerifyBlobKzgProof.HashBuffers

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment ImageLoaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open EthLib.Cryptography.Kzg (Blob Bytes48)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.VerifyBlobKzgProof (Layout Input Space Workspace Data HashBuffers reads writes)

def sharedFixed (image : Image) (base : Val) (cpu : Cpu) (r : Region) : Prop :=
  r ∈ sharedRegions image base cpu ∧ r ≠ blobRegion cpu ∧ r ≠ commitmentRegion cpu ∧ r ≠ capacityRegion cpu

structure BlobVerifierSite (image : Image) (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  fixedValid : ∀ r, sharedFixed image base cpu r → r.Valid
  fixedApart : ∀ w ∈ exclusiveRegions cpu, ∀ r, sharedFixed image base cpu r → w.Disjoint r
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  canonicalData : ∀ p, (scope image base cpu).protected p → canonical p = true
  grants : ScopedAuthority (scope image base cpu) authority
  readable : ∀ p, (scope image base cpu).protected p → authority.readable p
  writable : ∀ p, (scope image base cpu).exclusive p → authority.writable p
  execute : ∀ r ∈ [codeRegion image base, hashRegion image base,
    Crypto.Kzg.FrFromDigest.X86_64.codeRegion (callTarget image base false),
    Crypto.Kzg.FrFromDigest.X86_64.multiplyCodeRegion (callTarget image base false)],
    ∀ p, r.Contains p → authority.executable p
  executableReadonly : ∀ p, authority.executable p → ¬authority.writable p
  loaded : loaded (chunks image) base cpu
  hashLoaded : HashLoaded image base cpu
  baseAligned : base.toNat % 16 = 0
  domainLow : cpu.mem.readSize .q (domainBase base) = domainLowWord
  domainHigh : cpu.mem.readSize .q (domainBase base + 8#64) = domainHighWord
  digestImage : Digest.Loaded (callTarget image base false) cpu
  radixAlign : (Crypto.Kzg.FrFromDigest.X86_64.radixRegion (callTarget image base false)).base.toNat % 8 = 0
  poolAlign : (Crypto.Kzg.FrFromDigest.X86_64.constantsRegion (callTarget image base false)).base.toNat % 8 = 0

structure HashArgs (l : Layout) (k : Stack) (cpu : Cpu) : Prop where
  stack : cpu.regs.get .rsp = k.child
  blob : cpu.regs.get .rdi = l.blob
  key : cpu.regs.get .rsi = l.commitment
  temp : cpu.regs.get .rdx = l.temp.base
  output : cpu.regs.get .rcx = l.worker.z

variable {image : Image} {base : Val} {cpu : Cpu} {l : Layout} {k : Stack} {v : Input}
variable {authority : Authority}

variable (h : HashArgs l k cpu)

include h in
theorem HashArgs.frame : ownedStack cpu = stackRegion k.child 568 := by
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
theorem HashArgs.writes (r : Region) (hr : r ∈ exclusiveRegions cpu) : writes l k 568 r := by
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

end Crypto.Kzg.Challenge.X86_64
