import Proofs.P256PointLoad.RISCVReturnResult
import Proofs.P256PointLoad.RISCVPrefixTiming

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute dataEvents checkFragment)
open Crypto.AES128CTR.RISCV64 (observations observations_length)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

attribute [local irreducible] compareOutput finish

theorem finish_public {s t : CPU} (same : PublicAddresses s t)
    (decision : (execute compareOutput s).reg 14 = 0#64 ↔ (execute compareOutput t).reg 14 = 0#64) :
    finishTrace s = finishTrace t := by
  have checked : checkFragment frameImage 964 (compareOutput ++ [compareResult]) = true :=
    scan_checked
  have before := observations_public checked same.pc (by rw [finish_observations, finish_observations, same.stack])
  unfold finishTrace
  rw [before]
  by_cases accepted : (execute compareOutput s).reg 14 = 0#64
  · have acceptedT := decision.mp accepted
    simp only [if_pos accepted, if_pos acceptedT]
    apply congrArg (fun trace => observations ((compareOutput ++ [compareResult]).map Crypto.AES128CTR.RISCV64.Op.core) t ++ trace)
    have pos : (compareResult.step (execute compareOutput s)).pc = (compareResult.step (execute compareOutput t)).pc := by
      rw [(status_branch (execute compareOutput s)).1, (status_branch (execute compareOutput t)).1,
        if_pos accepted, if_pos acceptedT, (scan_effect s).pc, (scan_effect t).pc, same.pc]
    exact observations_public success_checked pos rfl
  · have rejectedT := fun h => accepted (decision.mpr h)
    simp only [if_neg accepted, if_neg rejectedT]

theorem return_public {base : Addr} {a b : Invocation base} {s t : CPU} {x y : Nat}
    (same : SamePublic a b) (left : Engine a s) (right : Engine b t)
    (pc : s.pc = t.pc) (leftValues : (workAt a.cpu).Computed s.mem x y) (rightValues : (workAt b.cpu).Computed t.mem x y) :
    finishTrace s ++ leaveTrace (finish s) = finishTrace t ++ leaveTrace (finish t) := by
  have start := same.addresses left right pc
  have compare := finish_public start ((curve_test left leftValues).trans (curve_test right rightValues).symm)
  have effectA := finish_effect s
  have effectB := finish_effect t
  have after : PublicAddresses (finish s) (finish t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [effectA.pc, effectB.pc, pc]
    · rw [effectA.stack, effectB.stack, start.stack]
    · rw [finish_keeps s 18 (.inl rfl), finish_keeps t 18 (.inl rfl), start.input]
    · rw [finish_keeps s 9 (.inr (.inl rfl)), finish_keeps t 9 (.inr (.inl rfl)), start.output]
    · rw [finish_keeps s 27 (.inr (.inr rfl)), finish_keeps t 27 (.inr (.inr rfl)), start.constants]
  exact congrArg₂ List.append compare (leave_public after)

theorem finish_trace_bound (s : CPU) : (finishTrace s ++ leaveTrace (finish s)).length ≤ 40 := by
  by_cases accepted : (execute compareOutput s).reg 14 = 0#64
  · simp only [finishTrace, if_pos accepted, leaveTrace, List.length_append, observations_length, List.length_map]
    decide +kernel
  · simp only [finishTrace, if_neg accepted, leaveTrace, List.length_append, List.length_nil, observations_length, List.length_map]
    decide +kernel

end Crypto.P256.PointLoad.RISCV64
