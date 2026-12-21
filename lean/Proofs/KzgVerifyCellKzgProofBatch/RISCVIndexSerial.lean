import Proofs.KzgBatchImages.RISCVIndexFlow

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BatchImages.IndexCheck.RISCV64

open Crypto.Baseline
open Crypto.KzgCellIndices.RISCV64
open Crypto.Kzg.VerifyBlobKzgProofBatch (ListBuffer)
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants Replay ScheduledExecution observations)

open Crypto.RISCV64 (Addr)
open Crypto.KzgCellIndices (allowed_index_read)
open Crypto.Reference.KzgCellIndices (check check_number_upstream)

namespace Entry
variable {b : ListBuffer} {q : Request} {root sp : Address} {s : CPU}

private theorem all_reads {base : Addr} (call : Invocation base) (j : Nat) (inside : j < inputCount call.cpu) :
    let address := call.cpu.reg 10 + BitVec.ofNat 64 (8 * j)
    address.toNat % 8 = 0 ∧ call.cpu.mem.canRead address 8 = true := by
  refine ⟨?_, allowed_index_read _ _ _ _ call.extent inside call.inputReadable⟩
  have aligned := call.aligned (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def serial (q : Request) (s : CPU) := Crypto.RISCV64.run (pointerCode q.indices) s

theorem native (h : Entry b q root sp s) :
    let out := serial q s
    Replay instructions (target q root) s (invocationOps s) (trace b q root) out ∧
    out.mem = s.mem ∧ out.pc = resume q root ∧ q.Result (out.reg 10) ∧
    ∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 10#5 → r ≠ 11#5 → out.reg r = s.reg r := by
  have countRead : s.mem.canRead (s.reg 11) 8 = true := by
    have h := Crypto.ARM64.Imported.caller_region_read s.mem (countRegion s) h.call.countValid
      h.call.countReadable 0 8 (by change 8 ≤ 8; decide)
    simpa [countRegion] using h
  obtain ⟨es, replay⟩ := pointer_native s h.call.pc h.call.image h.call.executable
    ⟨h.call.countAligned, countRead⟩ (all_reads h.call)
  let next := afterCount s
  have nextCount : next.reg 11 = BitVec.ofNat 64 (inputCount s) := by
    simp [next, afterCount, inputCount]
  have nextMem : next.mem = s.mem := rfl
  have nextPtr : next.reg 10 = s.reg 10 := by simp [next, afterCount]
  have nextLink : next.reg 1 = s.reg 1 := by simp [next, afterCount]
  have effect := native_outcome next (inputCount s) (loadedCount s).isLt nextCount
  simp only [nextMem, nextPtr] at effect
  have executed : Crypto.RISCV64.run (pointerCode (publicInput s)) s = Crypto.RISCV64.run (invocationCode (publicInput s)) next := by
    change Crypto.RISCV64.run ([loadCount] ++ invocationCode (publicInput s)) s = _
    rw [run_append, count_effect]
  have seen : es = trace b q root := by
    rw [replay.observations_eq]
    have obs := pointer_observations s
    change observations (invocationOps s) s =
      [.fetch s.pc 2,.read (s.reg 11) .double] :: invocationTrace (s.pc + 2) (s.reg 10) (publicInput s) at obs
    refine obs.trans ?_
    rw [h.pc,h.countPtr,h.ptr,h.decode]
    rfl
  subst es
  change Outcome next (Crypto.RISCV64.run (invocationCode (publicInput s)) next)
    (check (publicInput s)) at effect
  dsimp only [serial]
  rw [← h.decode]
  refine ⟨replay,?_,?_,?_,?_⟩
  · rw [executed]
    exact effect.memory
  · rw [executed,effect.returnTo,nextLink,h.link]
    exact Crypto.Poly1305.RISCV64.align_link _ h.even
  · rw [executed,effect.value,check_number_upstream]
    rw [h.decode]
    exact Request.result h.accepted
  · intro r a b c d
    rw [executed,effect.preserved r a b c d]
    by_cases zero : r = 0#5
    · subst r
      rfl
    simp [next,afterCount,d,zero]

private theorem scanCost (pc ptr : Address)
    (xs : List Crypto.Reference.KzgCellIndices.IndexBytes) :
    (scanTrace pc ptr xs).length ≤ 5 * xs.length + 2 := by
  induction xs generalizing pc ptr with
  | nil => exact Nat.le_refl 2
  | cons a xs ih =>
    simp only [scanTrace,List.length_cons,List.length_append,List.length_nil]
    split
    · simp only [List.length_append,List.length_cons,List.length_nil]
      have := ih (pc + if xs.isEmpty then 14 else 0) (ptr + 8)
      omega
    · simp only [finishTrace,List.length_cons,List.length_nil]
      omega

theorem traceCost (b : ListBuffer) (q : Request) (root : Address) :
    (trace b q root).length ≤ 5 * q.indices.length + 5 := by
  simp only [trace,invocationTrace,List.length_cons]
  split
  · simp only [finishTrace,List.length_cons,List.length_nil]
    omega
  · rw [List.length_cons]
    have := scanCost (target q root + 2 + 6) (data b q) q.indices
    omega

#print axioms traceCost
#print axioms native
end Entry
end Crypto.Kzg.BatchImages.IndexCheck.RISCV64
