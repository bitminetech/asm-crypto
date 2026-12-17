import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMItemSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMTransfer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

structure HeldFrame (s : State) (b : Buffers) (u v : State) : Prop where
  spills : Same u.mem v.mem (spill s)
  output : Same u.mem v.mem b.output
  platform : FixedCPU u v

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}

theorem HeldFrame.trans (a : HeldFrame s b u v) (d : HeldFrame s b v w) :
    HeldFrame s b u w :=
  ⟨a.spills.trans d.spills,a.output.trans d.output,
    a.platform.trans d.platform⟩

theorem Coupled.held (same : Coupled (ownership b (Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.stack s) fixed) u v)
    (a : EntryData s b q fixed) : HeldFrame s b u v :=
  ⟨fun p hit => same.cell p (.inr (.inl (a.spill_inside p hit))),
    fun p hit => same.cell p (.inr (.inr (.inr hit))),
    same.fixed⟩

theorem Launch.held {c : CallSite} (l : Launch s u v c base)
    (_a : EntryData s b q fixed) : HeldFrame s b u v := by
  refine ⟨?_,?_,l.fixed⟩ <;> rw [l.memory] <;> exact fun _ _ => rfl

theorem HeldFrame.store (a : EntryData s b q fixed) (ready : b.Ready q) (i : Fin q.m)
    (effect : v.mem = b.insert q.m i.val u.mem)
    (fixedCPU : FixedCPU u v) : HeldFrame s b u v := by
  refine ⟨?_,?_,fixedCPU⟩
  · rw [effect]
    exact write_away _ _ _ (ready.slot i).1 fun p hit =>
      a.regions.stackStorage p ⟨a.spill_inside p hit.2,Iteration.inside_slot ready i p hit.1⟩
  · rw [effect]
    exact write_away _ _ _ (ready.slot i).1 fun p hit =>
      ready.separate p ⟨Iteration.inside_slot ready i p hit.1,hit.2⟩

theorem HeldFrame.same (b : Buffers) (s : State) (mem : v.mem = u.mem)
    (platform : FixedCPU u v) : HeldFrame s b u v := by
  refine ⟨?_,?_,platform⟩ <;> rw [mem] <;> exact fun _ _ => rfl

#print axioms HeldFrame.store
#print axioms Coupled.held
#print axioms Launch.held
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
