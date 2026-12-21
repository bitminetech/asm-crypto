import Proofs.KzgBatchImages.IndexInput
import Proofs.KzgCellIndices.X86Baseline

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BatchImages.IndexCheck.X86_64

open Crypto.Baseline
open Crypto.KzgCellIndices.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch (ListBuffer)
open X86
open Crypto.X86_64 (Event ReportedAccess byteView byteView_read64)
open Crypto.Poly1305.X86_64 (loaded DataPermitted Replay ScheduledExecution observations)

def target (q : Request) (root : Address) :=
  root - match q with | .cell _ => 656 | .recover _ => 3104

def resume (q : Request) (root : Address) :=
  root + match q with | .cell _ => 144 | .recover _ => 131

/-- The CALL has already pushed the return address. The saved count
is at VCS_N + 8 for verification and RCS_N + 8 for recovery. -/
def displacement : Request → Address
  | .cell _ => 120
  | .recover _ => 8

def stackReads (q : Request) (sp : Address) : Region :=
  ⟨sp,(displacement q).toNat + 8⟩

structure Entry (b : ListBuffer) (q : Request) (root sp : Address) (s : Cpu) where
  accepted : q.Accepted
  raw : Stored b q (byteView s.mem)
  pc : s.rip = target q root
  valid : (⟨target q root,39⟩ : Region).Valid
  ptr : s.regs.get .rdi = data b q
  stack : s.regs.get .rsp = sp
  align : sp.toNat % 16 = 8
  link : s.mem.readSize .q (s.regs.get .rsp) = resume q root
  authority : Authority
  live : s.ms = none
  loadedCode : loaded instructions (target q root) s
  executable : ∀ j < Crypto.Keccak256.byteLength instructions,
    canonical (target q root + BitVec.ofNat 64 j) = true ∧
    authority.executable (target q root + BitVec.ofNat 64 j)
  canonicalLink : canonical (resume q root) = true
  countPtr : s.regs.get .rsi = sp + displacement q
  saved : (s.mem.readSize .q (sp + displacement q)).toNat = q.indices.length
  stackValid : (stackReads q sp).Valid
  stackRead : ∀ p, (stackReads q sp).Contains p → canonical p = true ∧ authority.readable p
  read : ∀ p, b.area.Contains p → canonical p = true ∧ authority.readable p

def trace (b : ListBuffer) (q : Request) (root sp : Address) : List Event :=
  let base := target q root
  (base,loadCount,[⟨false,sp + displacement q,8⟩]) ::
    invocationTrace (base + 3) (data b q) sp q.indices

namespace Entry
variable {b : ListBuffer} {q : Request} {root sp : Address} {s : Cpu}

theorem length (h : Entry b q root sp s) : inputCount s = q.indices.length := by
  rw [inputCount,loadedCount,h.countPtr]
  exact h.saved

theorem decode (h : Entry b q root sp s) : publicInput s = q.indices := by
  rw [publicInput,h.length,h.ptr]
  rw [show s.mem.readSize .q = (byteView s.mem).read64 from funext (byteView_read64 _)]
  exact h.raw.decode

private theorem countSlice (h : Entry b q root sp s) :
    (⟨sp + displacement q,8⟩ : Region).Valid ∧
    ∀ p, (⟨sp + displacement q,8⟩ : Region).Contains p → (stackReads q sp).Contains p := by
  cases q <;> exact ⟨Crypto.HMACSHA256.regionSlice_valid _ _ _ h.stackValid (Nat.le_refl _),
    Crypto.HMACSHA256.regionSlice_inside _ _ _ h.stackValid (Nat.le_refl _)⟩

private theorem returnSlice (h : Entry b q root sp s) :
    (⟨sp,8⟩ : Region).Valid ∧
    ∀ p, (⟨sp,8⟩ : Region).Contains p → (stackReads q sp).Contains p := by
  have := h.stackValid
  have fit : 8 ≤ (stackReads q sp).bytes := by exact Nat.le_add_left _ _
  change sp.toNat + (stackReads q sp).bytes ≤ 2^64 at this
  refine ⟨by change sp.toNat + 8 ≤ 2^64; omega,?_⟩
  rintro p ⟨lo,hi⟩
  exact ⟨lo,Nat.lt_of_lt_of_le hi (Nat.add_le_add_left fit _)⟩

def call (h : Entry b q root sp s) : Invocation (target q root) where
  cpu := s
  pc := h.pc
  codeValid := h.valid
  stackAligned := by rw [h.stack]; exact h.align
  aligned := fun _ => by rw [h.ptr]; exact h.raw.valid.alignment
  extent := by rw [h.ptr,h.length]; exact h.raw.extent.1
  inputReadable := by
    rw [h.ptr,h.length]
    exact fun p hit => h.read _ (h.raw.extent.2 p hit)
  authority := h.authority
  live := h.live
  image := h.loadedCode
  executable := h.executable
  countAligned := by
    rw [h.countPtr,BitVec.toNat_add]
    have := h.align
    have d : (displacement q).toNat % 8 = 0 := by cases q <;> simp [displacement]
    omega
  countValid := by
    rw [countRegion,h.countPtr]
    exact h.countSlice.1
  countReadable := by
    rintro p ⟨j,hj,rfl⟩
    rw [h.countPtr]
    exact h.stackRead _ (h.countSlice.2 _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ h.countSlice.1 j hj))
  retValid := by
    rw [returnRegion,h.stack]
    exact h.returnSlice.1
  retReadable := by
    rintro p ⟨j,hj,rfl⟩
    rw [h.stack]
    exact h.stackRead _ (h.returnSlice.2 _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ h.returnSlice.1 j hj))
  link := by rw [h.link]; exact h.canonicalLink

theorem run (h : Entry b q root sp s) (env : h.call.Environment) :
    let events := trace b q root sp
    ∃ serial out, Replay instructions (target q root) h.authority s (pointerCode q.indices) events serial ∧
      ScheduledExecution instructions (target q root) h.authority env 0 s events out ∧
      events.length ≤ 5 * q.indices.length + 5 ∧ Result h.call out ∧
      out.rip = resume q root ∧ q.Result (out.regs.get .rax) ∧
      ∀ e ∈ events, CallAccess (scope (target q root) s) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨serial,out,es,replay,path,bound,post,access⟩ := run_call h.call env
  have seen : es = trace b q root sp := by
    rw [replay.observations_eq]
    have obs := pointer_observes (target q root) s h.pc h.live
      (h.executable 8 (by decide)).1 (h.executable 27 (by decide)).1 (h.executable 33 (by decide)).1
    change observations (pointerCode (publicInput s)) s =
      (s.rip,loadCount,[⟨false,s.regs.get .rsi,8⟩]) ::
      invocationTrace (s.rip + 3) (s.regs.get .rdi) (s.regs.get .rsp) (publicInput s) at obs
    refine obs.trans ?_
    rw [h.pc,h.countPtr,h.ptr,h.decode,h.stack]
    rfl
  subst es
  change _ ≤ 5 * inputCount s + 5 at bound
  rw [h.length] at bound
  refine ⟨serial,out,?_,path,bound,post,post.returns.trans h.link,?_,access⟩
  · rw [← h.decode]; exact replay
  · rw [post.value]
    change q.Result (BitVec.ofNat 64 (Crypto.Reference.KzgCellIndices.upstreamStatus (publicInput s)))
    rw [h.decode]
    exact Request.result h.accepted

#print axioms call
#print axioms run
end Entry
end Crypto.Kzg.BatchImages.IndexCheck.X86_64
