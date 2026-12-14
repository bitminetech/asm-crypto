import Proofs.BlsG1AddAffine.X86ADXStart
import Proofs.BlsG1AddAffine.PlanValues

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (Operation pointValue)

abbrev firstValues (s : Cpu) := inputValue (layout s) (byteView s.mem) false
abbrev secondValues (s : Cpu) := inputValue (layout s) (byteView s.mem) true

theorem run_projections {base : Val} (c : Invocation base) {s : Cpu}
    (before : AtWrapper c s 0x140)
    (initial : View (layout c.cpu) (byteView s.mem) (firstValues c.cpu) (secondValues c.cpu) (fun _ => none)) :
    ∃ out events work, LinkedReplay (family base) c.authority s events out ∧
      StagesWalk c projectionSites s events out ∧ AtWrapper c out 0x18f ∧
      View (layout c.cpu) (byteView out.mem) (firstValues c.cpu) (secondValues c.cpu) work ∧
      PlanExecution (layout c.cpu) projectionStages (byteView s.mem) (byteView out.mem) ∧
      runPlan Operation.residue (firstValues c.cpu) (secondValues c.cpu) (fun _ => none) projectionStages = some work ∧
      projected work = some (projectionValues (layout c.cpu) (byteView c.cpu.mem)) := by
  obtain ⟨work,ran,projectedValue⟩ := projection_plan (layout c.cpu) (byteView c.cpu.mem) c.canonicalInput
  have checked := full_sites.1
  have order := field_sites.2.1
  have ⟨out,ev,path,walk,next,visible,effect⟩ := run_plan c (result := work) checked (fun p h => List.mem_append_left _ h) before initial
    (c.canonicalInput false) (c.canonicalInput true) (by intro i x impossible; cases impossible) (by rwa [order])
  rw [order] at effect
  exact ⟨out,ev,work,path,walk,next,visible,effect,ran,projectedValue⟩

theorem run_generic {base : Val} (c : Invocation base) {s : Cpu} {work : Fin 13 → Option Nat}
    (before : AtWrapper c s 0x335)
    (initial : View (layout c.cpu) (byteView s.mem) (firstValues c.cpu) (secondValues c.cpu) work)
    (projection : runPlan Operation.residue (firstValues c.cpu) (secondValues c.cpu)
        (fun _ => none) projectionStages = some work) :
    ∃ out events, LinkedReplay (family base) c.authority s events out ∧
      StagesWalk c genericSites s events out ∧ AtWrapper c out 0x578 ∧
      PlanExecution (layout c.cpu) genericStages (byteView s.mem) (byteView out.mem) ∧
      pointValue (byteView out.mem) ((layout c.cpu).work+480#64) = genericValues (layout c.cpu) (byteView c.cpu.mem) := by
  obtain ⟨final,calculated,value⟩ := generic_plan (layout c.cpu) (byteView c.cpu.mem) c.canonicalInput
  rw [runPlan_append, projection] at calculated
  have suffix : runPlan Operation.residue (firstValues c.cpu) (secondValues c.cpu) work genericStages = some final := calculated
  have canonical : WorkCanonical work := PlanValues.work_canonical_after (by intro _ _ none; cases none) projection
  have order := field_sites.2.2.2
  have ⟨out,ev,path,walk,next,visible,effect⟩ := run_plan c (result := final) full_sites.2 (fun p h => List.mem_append_right _ h) before initial
    (c.canonicalInput false) (c.canonicalInput true) canonical (by rwa [order])
  rw [order] at effect
  exact ⟨out,ev,path,walk,next,effect,PlanValues.polynomial_slots visible value⟩

end Crypto.BlsG1AddAffine.X86_64.ADX
