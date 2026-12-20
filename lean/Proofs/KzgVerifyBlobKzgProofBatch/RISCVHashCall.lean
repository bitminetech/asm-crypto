import Proofs.KzgVerifyBlobKzgProofBatch.HashBuffers
import Proofs.KzgVerifyBlobKzgProof.RISCVHashSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash
open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.Challenge.RISCV64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout Ready Data reads writes Buffers)

structure Args (l : Layout) (k : BitVec 64) (cpu : CPU) : Prop where
  stack : cpu.reg 2#5 = k
  blob : cpu.reg 10#5 = l.source.base
  key : cpu.reg 11#5 = l.commit.base
  temp : cpu.reg 12#5 = l.row.temp.base
  output : cpu.reg 13#5 = l.row.z.base

variable {image : Image} {base : Addr} {cpu : CPU} {l : Layout} {k : BitVec 64} {b : Blob} {c : Bytes48}

variable (h : Args l k cpu)

include h in
theorem Args.frame : ownedStack cpu = stackRegion k 592 := by
  unfold ownedStack
  rw [h.stack]
  rfl

include h in
theorem Args.source : blobRegion cpu = l.source := by
  unfold blobRegion
  rw [h.blob]
  rfl

include h in
theorem Args.commit : commitmentRegion cpu = l.commit := by
  unfold commitmentRegion
  rw [h.key]
  rfl

include h in
theorem Args.result : resultRegion cpu = l.row.z := by
  unfold resultRegion
  rw [h.output]
  rfl

include h in
theorem Args.work : workRegion cpu = l.hashWork := by
  unfold workRegion scratchData
  rw [h.temp]
  rfl

include h in
theorem Args.header : capacityRegion cpu = l.hashHeader := by
  unfold capacityRegion
  rw [h.temp]
  simp only [Crypto.Kzg.VerifyBlobKzgProofBatch.Hash.Layout.hashHeader,Crypto.HMACSHA256.regionSlice,BitVec.add_zero]

include h in
theorem Args.writes (r : Region) (hr : r ∈ exclusiveRegions cpu) : writes l k 592 r := by
  simpa only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false,h.result,h.work,h.frame] using hr

include h in
theorem Args.reads (r : Region) (hr : r ∈ sharedRegions image base cpu) :
    reads l r ∨ sharedFixed image base cpu r := by
  by_cases b : r = blobRegion cpu
  · exact .inl (.inl (b.trans h.source))
  by_cases c : r = commitmentRegion cpu
  · exact .inl (.inr (.inl (c.trans h.commit)))
  by_cases a : r = capacityRegion cpu
  · exact .inl (.inr (.inr (a.trans h.header)))
  exact .inr ⟨hr,b,c,a⟩

variable (h : Args l k cpu) (site : BlobVerifierSite image base cpu)

include h site in
theorem Args.valid (w : Buffers l k 592) :
    ∀ r ∈ sharedRegions image base cpu ++ exclusiveRegions cpu, r.Valid := by
  intro r hr
  rcases List.mem_append.mp hr with a|a
  · exact (h.reads r a).elim (w.input r) (site.fixedValid r)
  · exact w.output r (h.writes r a)

include h site in
theorem Args.borrow (w : Buffers l k 592) :
    ∀ x ∈ exclusiveRegions cpu, ∀ r ∈ sharedRegions image base cpu, x.Disjoint r := by
  intro x hx r hr
  exact (h.reads r hr).elim (w.borrow x (h.writes x hx) r) (site.fixedApart x hx r)

include h in
theorem Args.aligned (w : Ready l k 592) :
    ∀ r ∈ [blobRegion cpu, commitmentRegion cpu, resultRegion cpu, workRegion cpu],
      r.base.toNat % 8 = 0 := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,h.source,h.commit,h.result,h.work] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact w.alignment.1
  · exact w.alignment.2.1
  · exact w.alignment.2.2.1
  · exact w.alignment.2.2.2

def Args.invoke (h : Args l k cpu) (site : BlobVerifierSite image base cpu)
    (w : Ready l k 592)
    (pc : cpu.pc = base)
    (header : cpu.mem.read64 l.row.temp.base = 131240#64)
    {m : Arm64.Memory} (data : Data l b c m) (same : ∀ p, cpu.mem.read8 p = m.read8 p) : FullInvocation image base := by
  have buffers := w.buffers
  refine {
    cpu := cpu
    blob := b
    commitment := c
    pc := pc
    enough := by rw [h.temp,header];decide
    availableStack := by rw [h.stack];exact w.room
    aligned := h.aligned w
    valid := h.valid site buffers
    borrow := h.borrow site buffers
    resultWork := by rw [h.result,h.work];exact buffers.zWork
    stackResult := by rw [h.frame,h.result];exact buffers.frameZ
    stackWork := by rw [h.frame,h.work];exact buffers.frameWork
    baseAligned := site.baseAligned
    stackAligned := site.stackAligned
    returnAligned := site.returnAligned
    readable := site.readable
    writable := site.writable
    permissions := site.permissions
    wrapper := site.wrapper
    wrapperExecutable := site.wrapperExecutable
    hash := site.hash
    domainLow := site.domainLow
    domainHigh := site.domainHigh
    digestImage := site.digestImage
    digestAlign := site.digestAlign
    multiplyAlign := site.multiplyAlign
    radixAlign := site.radixAlign
    constantsAlign := site.constantsAlign
    blobBytes := ?_
    commitmentBytes := ?_
  }
  · intro i
    rw [h.source,same]
    exact data.source_bytes i
  · intro i
    rw [h.commit,same]
    exact data.commit_bytes i

#print axioms Args.valid
#print axioms Args.borrow
#print axioms Args.aligned
#print axioms Args.invoke
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash
