import Proofs.KzgVerifyBlobKzgProofBatch.HashBuffers
import Proofs.KzgVerifyBlobKzgProof.X86HashSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Hash
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.Challenge.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout Ready Data reads writes Buffers)

structure Args (l : Layout) (k : BitVec 64) (cpu : Cpu) : Prop where
  stack : cpu.regs.get .rsp = k
  blob : cpu.regs.get .rdi = l.source.base
  key : cpu.regs.get .rsi = l.commit.base
  temp : cpu.regs.get .rdx = l.row.temp.base
  output : cpu.regs.get .rcx = l.row.z.base

variable {image : Crypto.Kzg.Challenge.X86_64.Image} {base : Val} {cpu : Cpu} {l : Layout} {k : BitVec 64} {b : Blob} {c : Bytes48}
variable {authority : Authority}

variable (h : Args l k cpu)

include h in
theorem Args.frame : ownedStack cpu = stackRegion k 568 := by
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
theorem Args.writes (r : Region) (hr : r ∈ exclusiveRegions cpu) : writes l k 568 r := by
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

variable (h : Args l k cpu) (site : BlobVerifierSite image base cpu authority)

include h site in
theorem Args.valid (w : Buffers l k 568) :
    ∀ r ∈ sharedRegions image base cpu ++ exclusiveRegions cpu, r.Valid := by
  intro r hr
  rcases List.mem_append.mp hr with a|a
  · exact (h.reads r a).elim (w.input r) (site.fixedValid r)
  · exact w.output r (h.writes r a)

include h site in
theorem Args.borrow (w : Buffers l k 568) :
    ∀ x ∈ exclusiveRegions cpu, ∀ r ∈ sharedRegions image base cpu, x.Disjoint r := by
  intro x hx r hr
  exact (h.reads r hr).elim (w.borrow x (h.writes x hx) r) (site.fixedApart x hx r)

include h in
theorem Args.aligned (w : Ready l k 568) :
    ∀ r ∈ [blobRegion cpu, commitmentRegion cpu, resultRegion cpu, workRegion cpu],
      r.base.toNat % 8 = 0 := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,h.source,h.commit,h.result,h.work] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact w.alignment.1
  · exact w.alignment.2.1
  · exact w.alignment.2.2.1
  · exact w.alignment.2.2.2

def Args.invoke (h : Args l k cpu) (site : BlobVerifierSite image base cpu authority)
    (w : Ready l k 568)
    (pc : cpu.rip = base) (live : cpu.ms = none) (df : cpu.flags.df = false)
    (header : (Crypto.X86_64.byteView cpu.mem).read64 l.row.temp.base = 131240#64)
    (data : Data l b c (Crypto.X86_64.byteView cpu.mem)) : FullInvocation image base := by
  have buffers := w.buffers
  refine {
    cpu := cpu
    blob := b
    commitment := c
    pc := pc
    authority := authority
    live := live
    direction := df
    enough := by rw [h.temp,Crypto.X86_64.byteView_read64,header];decide
    availableStack := by rw [h.stack];exact w.room
    aligned := h.aligned w
    valid := h.valid site buffers
    borrow := h.borrow site buffers
    resultWork := by rw [h.result,h.work];exact buffers.zWork
    stackResult := by rw [h.frame,h.result];exact buffers.frameZ
    stackWork := by rw [h.frame,h.work];exact buffers.frameWork
    stackAligned := site.stackAligned
    returnCanonical := site.returnCanonical
    canonicalData := site.canonicalData
    grants := site.grants
    readable := site.readable
    writable := site.writable
    execute := site.execute
    executableReadonly := site.executableReadonly
    loaded := site.loaded
    hashLoaded := site.hashLoaded
    baseAligned := site.baseAligned
    domainLow := site.domainLow
    domainHigh := site.domainHigh
    digestImage := site.digestImage
    radixAlign := site.radixAlign
    poolAlign := site.poolAlign
    blobBytes := ?_
    commitmentBytes := ?_
  }
  · intro i
    rw [h.source]
    exact data.source_bytes i
  · intro i
    rw [h.commit]
    exact data.commit_bytes i

#print axioms Args.valid
#print axioms Args.borrow
#print axioms Args.aligned
#print axioms Args.invoke
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Hash
