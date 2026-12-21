import Proofs.KzgBatchImages.IndexInput
import Proofs.KzgCellIndices.RISCV64Baseline

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BatchImages.IndexCheck.RISCV64

open Crypto.Baseline
open Crypto.KzgCellIndices.RISCV64
open Crypto.Kzg.VerifyBlobKzgProofBatch (ListBuffer)
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants Replay ScheduledExecution observations)

def target (q : Request) (root : Address) :=
  root - match q with | .cell _ => 784 | .recover _ => 13312

def resume (q : Request) (root : Address) :=
  root + match q with | .cell _ => 122 | .recover _ => 110

structure Entry (b : ListBuffer) (q : Request) (root sp : Address) (s : CPU) : Prop where
  accepted : q.Accepted
  raw : Stored b q s.mem
  pc : s.pc = target q root
  valid : (⟨target q root,32⟩ : Region).Valid
  ptr : s.reg 10 = data b q
  stack : s.reg 2 = sp
  align : sp.toNat % 16 = 0
  link : s.reg 1 = resume q root
  loadedCode : loaded instructions (target q root) s
  executable : CodeGrants instructions (target q root) s
  even : (resume q root).toNat % 2 = 0
  countPtr : s.reg 11 = (count b).base
  read : ∀ p, b.area.Contains p → s.mem.canRead p 1 = true

def trace (b : ListBuffer) (q : Request) (root : Address) : List (List Access) :=
  let base := target q root
  [.fetch base 2,.read (count b).base .double] :: invocationTrace (base + 2) (data b q) q.indices

namespace Entry
variable {b : ListBuffer} {q : Request} {root sp : Address} {s : CPU}

theorem length (h : Entry b q root sp s) : inputCount s = q.indices.length := by
  rw [inputCount,loadedCount,h.countPtr]
  exact h.raw.header.countField

theorem decode (h : Entry b q root sp s) : publicInput s = q.indices := by
  rw [publicInput,h.length,h.ptr]
  exact h.raw.decode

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
  image := h.loadedCode
  executable := h.executable
  link := by rw [h.link]; exact h.even
  countAligned := by rw [h.countPtr]; exact h.raw.field.2.1
  countValid := by rw [countRegion,h.countPtr]; exact h.raw.field.1
  countReadable := by
    rw [countRegion,h.countPtr]
    exact fun p hit => h.read _ (h.raw.field.2.2 p hit)

theorem run (h : Entry b q root sp s) (env : h.call.Environment) :
    let events := trace b q root
    ∃ serial out, Replay instructions (target q root) s (invocationOps s) events serial ∧
      ScheduledExecution instructions (target q root) env.schedule 0 s (invocationOps s) events out ∧
      events.length ≤ 5 * q.indices.length + 5 ∧ Result h.call out ∧
      out.pc = resume q root ∧ q.Result (out.reg 10) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope (target q root) s) (memoryEvent a) := by
  obtain ⟨serial,out,es,replay,path,bound,post,access⟩ := run_call h.call env
  have seen : es = trace b q root := by
    rw [replay.observations_eq]
    have obs := pointer_observations s
    change observations (invocationOps s) s =
      [.fetch s.pc 2,.read (s.reg 11) .double] :: invocationTrace (s.pc + 2) (s.reg 10) (publicInput s) at obs
    refine obs.trans ?_
    rw [h.pc,h.countPtr,h.ptr,h.decode]
    rfl
  subst es
  change _ ≤ 5 * inputCount s + 5 at bound
  rw [h.length] at bound
  refine ⟨serial,out,?_,path,bound,post,post.returns.trans h.link,?_,access⟩
  · exact replay
  · rw [post.value]
    change q.Result (BitVec.ofNat 64 (Crypto.Reference.KzgCellIndices.upstreamStatus (publicInput s)))
    rw [h.decode]
    exact Request.result h.accepted

theorem sail (h : Entry b q root sp s) (env : SailEnvironment h.call) :
    let events := trace b q root
    ∃ out actual, ScheduledExecution instructions (target q root) env.legacy.schedule 0 s
        (invocationOps s) events out ∧
      sailTransfer.execution (call := h.call) env events out actual ∧
      events.length ≤ 5 * q.indices.length + 5 ∧ Result h.call out ∧
      out.pc = resume q root ∧ q.Result (out.reg 10) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope (target q root) s) (memoryEvent a) := by
  obtain ⟨_,out,_,path,bound,post,link,rc,access⟩ := h.run env.legacy
  obtain ⟨actual,exec⟩ := sailTransfer.realize (call := h.call) (events := trace b q root)
    (out := out) env path
  exact ⟨out,actual,path,exec,bound,post,link,rc,access⟩

#print axioms sail
#print axioms call
#print axioms run
end Entry
end Crypto.Kzg.BatchImages.IndexCheck.RISCV64
