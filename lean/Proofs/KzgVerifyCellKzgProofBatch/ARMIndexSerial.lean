import Proofs.KzgBatchImages.ARMIndexFlow

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BatchImages.IndexCheck.ARM64

open Crypto.Baseline
open Crypto.KzgCellIndices.ARM64
open Crypto.Kzg.VerifyBlobKzgProofBatch (ListBuffer)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution)

open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.KzgCellIndices (allowed_index_read)
open Crypto.Reference.KzgCellIndices (check check_number_upstream)

namespace Entry
variable {b : ListBuffer} {q : Request} {root sp : Address} {s : Arm64.State}

private theorem reads_all {base : Address} (call : Invocation base) (j : Nat) (inside : j < inputCount call.cpu) :
    call.cpu.mem.canRead (call.cpu.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true :=
  allowed_index_read _ _ _ _ call.extent inside call.inputReadable

private theorem count_read {base : Address} (call : Invocation base) :
    call.cpu.mem.canRead (call.cpu.readReg64 .x1) 8 = true := by
  have := caller_region_read call.cpu.mem (countRegion call.cpu) call.countValid
    call.countReadable 0 8 (by change 8 ≤ 8; decide)
  simpa [countRegion] using this

def serial (q : Request) (s : Arm64.State) := runDecoded (pointerCode q.indices) s

theorem native (h : Entry b q root sp s) :
    let out := serial q s
    Replay (image (target q root)) s (pointerCode q.indices) (trace b q root sp) out ∧
    out.mem = s.mem ∧ out.pc = resume q root ∧ q.Result (out.readReg64 .x0) ∧
    out.sp = s.sp ∧ out.status = s.status ∧ RegisterFrame nativeSaved s out := by
  obtain ⟨es,replay,effect,regs⟩ := pointer_native s h.pc h.loadedCode h.live
    (count_read h.call) (reads_all h.call)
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
  change Outcome s (runDecoded (pointerCode (publicInput s)) s)
    (check (publicInput s)) at effect
  dsimp only [serial]
  rw [← h.decode]
  refine ⟨replay,effect.memory,effect.returnTo.trans h.link,?_,effect.stack,effect.running,regs⟩
  rw [effect.value,check_number_upstream]
  rw [h.decode]
  exact Request.result h.accepted

private theorem scanCost (pc ptr sp link : Address)
    (xs : List Crypto.Reference.KzgCellIndices.IndexBytes) :
    (scanTrace pc sp ptr link xs).length ≤ 5 * xs.length + 2 := by
  induction xs generalizing pc ptr with
  | nil => exact Nat.le_refl 2
  | cons a xs ih =>
    simp only [scanTrace,List.length_cons,List.length_append,compareTrace,List.length_nil]
    split
    · simp only [List.length_append,latchTrace,List.length_cons,List.length_nil]
      have := ih (pc + if xs.isEmpty then 20 else 0) (ptr + 8)
      omega
    · simp only [finishTrace,List.length_cons,List.length_nil]
      omega

theorem traceCost (b : ListBuffer) (q : Request) (root sp : Address) :
    (trace b q root sp).length ≤ 5 * q.indices.length + 4 := by
  simp only [trace,invocationTrace,List.length_cons]
  have := scanCost (target q root + 4 + if q.indices.isEmpty then 24 else 4) (data b q) sp (resume q root) q.indices
  omega

#print axioms traceCost
#print axioms native
end Entry
end Crypto.Kzg.BatchImages.IndexCheck.ARM64
