import Proofs.KzgVerifyBlobKzgProof.RISCVHashSite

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

variable {image : Image} {base : Addr} {cpu : CPU} {l : Layout} {k : Stack} {v : Input}



variable (h : HashArgs l k cpu) (site : BlobVerifierSite image base cpu)

include h site in
theorem HashArgs.valid (w : HashBuffers l k 592) :
    ∀ r ∈ sharedRegions image base cpu ++ exclusiveRegions cpu, r.Valid := by
  intro r hr
  rcases List.mem_append.mp hr with a|a
  · exact (h.reads r a).elim (w.input r) (site.fixedValid r)
  · exact w.output r (h.writes r a)

include h site in
theorem HashArgs.borrow (w : HashBuffers l k 592) :
    ∀ x ∈ exclusiveRegions cpu, ∀ r ∈ sharedRegions image base cpu, x.Disjoint r := by
  intro x hx r hr
  exact (h.reads r hr).elim (w.borrow x (h.writes x hx) r) (site.fixedApart x hx r)

include h in
theorem HashArgs.aligned (w : Workspace l v) :
    ∀ r ∈ [blobRegion cpu, commitmentRegion cpu, resultRegion cpu, workRegion cpu],
      r.base.toNat % 8 = 0 := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,h.source,h.commit,h.result,h.work] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact w.valid.aligned .blob
  · exact w.valid.aligned .commitment
  · rw [VerifyImpl.Layout.at_slot]
    exact w.worker.aligned .z
  · exact w.hashWorkAligned

def HashArgs.invoke (h : HashArgs l k cpu) (site : BlobVerifierSite image base cpu)
    (s : Space l v k) (w : Workspace l v) (fit : 592 ≤ k.depth)
    (pc : cpu.pc = base)
    (header : cpu.mem.read64 l.temp.base = 131240#64)
    {m : Arm64.Memory} (data : Data l v m) (same : ∀ p, cpu.mem.read8 p = m.read8 p) : FullInvocation image base := by
  have buffers := s.hashBuffers w fit
  refine {
    cpu := cpu
    blob := v.blob
    commitment := v.commitment
    pc := pc
    enough := by rw [h.temp,header];decide
    availableStack := by rw [h.stack];exact fit.trans (Stack.available s.room)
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

theorem HashArgs.invoked_cpu (h : HashArgs l k cpu) (site : BlobVerifierSite image base cpu)
    (s : Space l v k) (w : Workspace l v) (fit : 592 ≤ k.depth)
    (pc : cpu.pc = base)
    (header : cpu.mem.read64 l.temp.base = 131240#64)
    {m : Arm64.Memory} (data : Data l v m) (same : ∀ p, cpu.mem.read8 p = m.read8 p) :
    (h.invoke site s w fit pc header data same).cpu = cpu := rfl

#print axioms HashArgs.valid
#print axioms HashArgs.borrow
#print axioms HashArgs.aligned
#print axioms HashArgs.invoked_cpu

end Crypto.Kzg.Challenge.RISCV64
