import Proofs.KzgBatchImages.IndexInput
import Proofs.KzgCellIndices.ARM64Baseline

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BatchImages.IndexCheck.ARM64

open Crypto.Baseline
open Crypto.KzgCellIndices.ARM64
open Crypto.Kzg.VerifyBlobKzgProofBatch (ListBuffer)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution)

def target (q : Request) (root : Address) :=
  root - match q with | .cell _ => 672 | .recover _ => 2928

def resume (q : Request) (root : Address) :=
  root + match q with | .cell _ => 168 | .recover _ => 136

structure Entry (b : ListBuffer) (q : Request) (root sp : Address) (s : Arm64.State) : Prop where
  accepted : q.Accepted
  raw : Stored b q s.mem
  pc : s.pc = target q root
  valid : (⟨target q root,44⟩ : Region).Valid
  ptr : s.readReg64 .x0 = data b q
  stack : s.sp = sp
  align : sp.toNat % 16 = 0
  link : s.readReg64 .lr = resume q root
  live : s.status = .Running
  loadedCode : (image (target q root)).CodeLoaded s.mem
  countPtr : s.readReg64 .x1 = (count b).base
  read : ∀ p, b.area.Contains p → s.mem.canRead p 1 = true

def trace (b : ListBuffer) (q : Request) (root sp : Address) : List InstructionObservation :=
  let base := target q root
  observation base (base + 4) sp [⟨false,(count b).base,8⟩] ::
    invocationTrace (base + 4) sp (data b q) (resume q root) q.indices

namespace Entry
variable {b : ListBuffer} {q : Request} {root sp : Address} {s : Arm64.State}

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
  live := h.live
  loaded := h.loadedCode
  countAligned := by rw [h.countPtr]; exact h.raw.field.2.1
  countValid := by rw [countRegion,h.countPtr]; exact h.raw.field.1
  countReadable := by
    rw [countRegion,h.countPtr]
    exact fun p hit => h.read _ (h.raw.field.2.2 p hit)

theorem run (h : Entry b q root sp s) (env : h.call.Environment) :
    let events := trace b q root sp
    ∃ serial out, Replay (image (target q root)) s (pointerCode q.indices) events serial ∧
      ScheduledExecution (image (target q root)) env 0 s events out ∧
      events.length ≤ 5 * q.indices.length + 4 ∧ Result h.call out ∧
      out.pc = resume q root ∧ q.Result (out.readReg64 .x0) ∧
      ∀ e ∈ events, CallAccess (scope (target q root) s) (observedAccessEvent e) := by
  obtain ⟨serial,out,es,replay,path,bound,post,access⟩ := run_call h.call env
  have seen : es = trace b q root sp := by
    rw [replay_observations replay]
    have read := Crypto.ARM64.Imported.caller_region_read s.mem _ h.call.countValid
      h.call.countReadable 0 8 (by change 8 ≤ 8; decide)
    have obs := pointer_observes s (by simpa [countRegion,call] using read)
      (fun j hj => Crypto.KzgCellIndices.allowed_index_read _ _ _ _ h.call.extent hj h.call.inputReadable)
    change observations (pointerCode (publicInput s)) s =
      observation s.pc (s.pc + 4) s.sp [⟨false,s.readReg64 .x1,8⟩] ::
        invocationTrace (s.pc + 4) s.sp (s.readReg64 .x0) (s.readReg64 .lr) (publicInput s) at obs
    refine obs.trans ?_
    rw [h.pc,h.countPtr,h.ptr,h.decode,h.stack,h.link]
    rfl
  subst es
  change _ ≤ 5 * inputCount s + 4 at bound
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
end Crypto.Kzg.BatchImages.IndexCheck.ARM64
