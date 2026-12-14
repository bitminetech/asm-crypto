import Proofs.BlsG1AddAffine.RISCVStart
import Proofs.BlsG1AddAffine.PlanValues

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG1Double (Operation pointValue)

abbrev firstValues (s : CPU) := inputValue (layout s) s.mem false
abbrev secondValues (s : CPU) := inputValue (layout s) s.mem true

theorem run_projections {base : Addr} (c : Invocation base) {s : CPU}
    (before : AtWrapper c.cpu s 0x98)
    (initial : View (layout c.cpu) s.mem (firstValues c.cpu) (secondValues c.cpu) (fun _ => none)) :
    ∃ out events work, Path c.cpu s events out ∧
      StagesWalk c.cpu projectionSites s events out ∧ AtWrapper c.cpu out 0xc8 ∧
      View (layout c.cpu) out.mem (firstValues c.cpu) (secondValues c.cpu) work ∧
      PlanExecution (layout c.cpu) projectionStages s.mem out.mem ∧
      runPlan Operation.residue (firstValues c.cpu) (secondValues c.cpu) (fun _ => none) projectionStages = some work ∧
      projected work = some (projectionValues (layout c.cpu) c.cpu.mem) := by
  obtain ⟨work,ran,projectedValue⟩ := projection_plan (layout c.cpu) c.cpu.mem c.canonical
  have checked := exact_sites.1
  have order := field_sites.2.1
  have ⟨out,ev,path,walk,next,visible,effect⟩ := run_plan c (result := work) checked
      (by rw [field_sites.2.1]; exact fun _ h => List.mem_append_left _ h) before initial
    (c.canonical false) (c.canonical true) (by intro i x impossible; cases impossible) (by rwa [order])
  rw [order] at effect
  exact ⟨out,ev,work,path,walk,next,visible,effect,ran,projectedValue⟩

theorem run_generic {base : Addr} (c : Invocation base) {s : CPU} {work : Fin 13 → Option Nat}
    (before : AtWrapper c.cpu s 0x17e)
    (initial : View (layout c.cpu) s.mem (firstValues c.cpu) (secondValues c.cpu) work)
    (projection : runPlan Operation.residue (firstValues c.cpu) (secondValues c.cpu)
        (fun _ => none) projectionStages = some work) :
    ∃ out events, Path c.cpu s events out ∧
      StagesWalk c.cpu genericSites s events out ∧ AtWrapper c.cpu out 0x256 ∧
      PlanExecution (layout c.cpu) genericStages s.mem out.mem ∧
      pointValue out.mem ((layout c.cpu).work+480#64) = genericValues (layout c.cpu) c.cpu.mem := by
  obtain ⟨final,calculated,value⟩ := generic_plan (layout c.cpu) c.cpu.mem c.canonical
  rw [runPlan_append, projection] at calculated
  have suffix : runPlan Operation.residue (firstValues c.cpu) (secondValues c.cpu) work genericStages = some final := calculated
  have canonical : WorkCanonical work := PlanValues.work_canonical_after (by intro _ _ none; cases none) projection
  have order := field_sites.2.2.2
  have ⟨out,ev,path,walk,next,visible,effect⟩ := run_plan c (result := final) exact_sites.2
      (by rw [field_sites.2.2.2]; exact fun _ h => List.mem_append_right _ h) before initial
    (c.canonical false) (c.canonical true) canonical (by rwa [order])
  rw [order] at effect
  exact ⟨out,ev,path,walk,next,effect,PlanValues.polynomial_slots visible value⟩

end Crypto.BlsG1AddAffine.RISCV64
