import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHeldFrame
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMInvoked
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

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}

namespace Iteration
variable {i : Fin (j.size q)} {es : Record} {tick : Nat}
theorem Invoked.held (a : EntryData s b q fixed) (l : Launch s v u j.site.call base)
    {env : BorrowEnvironment (ownership b (stack s) fixed) (fun _ => True)}
    (actual : Invoked base a.regions env tick u j i es w) :
    HeldFrame s b u w := by
  cases actual with
  | commit h run | proof h run =>
    refine ⟨?_,(PointEntry.stable h a.regions env tick run).output,
      ⟨run.result.platform.1,run.result.platform.2.1,run.result.platform.2.2.1,run.result.platform.2.2.2⟩⟩
    intro p hit
    refine PointEntry.keeps h a.regions env tick run p (.inr (.inl (a.spill_inside p hit))) ?_
    rintro (st|dest)
    · exact l.frame.separate 2736 (by decide) p ⟨st,hit⟩
    · exact a.regions.stackStorage p ⟨a.spill_inside p hit,h.point_inside p dest⟩
  | cell h run =>
    refine ⟨?_,run.stable.output,
      ⟨congrFun run.result.abi.nonvolatile 0,run.result.abi.vectors,run.result.abi.fpsr,run.result.abi.threadPointer⟩⟩
    intro p hit
    refine run.keeps p (.inr (.inl (a.spill_inside p hit))) ?_
    rintro (st|dest)
    · exact l.frame.separate 224 (by decide) p ⟨st,hit⟩
    · exact a.regions.stackStorage p ⟨a.spill_inside p hit,h.work p dest⟩

#print axioms Invoked.held
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
