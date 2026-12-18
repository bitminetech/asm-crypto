import Proofs.BlsG2Decode.ARMEntry

set_option maxRecDepth 15000
set_option maxHeartbeats 2600000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_state compare_branch_pure)

def parserNext (rejected : Bool) : Address := if rejected then 260 else 52

def subgroupNext (accepted : Bool) : Address := if accepted then 72 else 260

theorem parser_branch {base : Address} {s : State}
    (here : s.pc = base + 48#64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    let rejected := s.readReg64 .x0 != 0#64
    let t := s.setPC (base + parserNext rejected)
    LinkedExecution (imageAt base) s [⟨s.pc, t.pc, s.sp, s.sp, []⟩] t := by
  have target : execute parserBranch s = s.setPC (base + parserNext (s.readReg64 .x0 != 0#64)) := by
    rw [parserBranch, compare_branch_state]
    cases h : s.readReg64 .x0 != 0#64 <;>
      simp [parserNext, here, State.advancePC, State.setPC, BitVec.add_assoc]
  have run := branch fragments.2.2.1 (.pure (compare_branch_pure true .x0 212))
    here (by decide) loaded live (by rw [target]; exact live)
  have observed : instructionObservation parserBranch s =
      ⟨s.pc, (s.setPC (base + parserNext (s.readReg64 .x0 != 0#64))).pc, s.sp, s.sp, []⟩ := by
    change (⟨s.pc, (execute parserBranch s).pc, s.sp, (execute parserBranch s).sp, []⟩ :
      InstructionObservation) = _
    rw [target]
    rfl
  rw [target, observed] at run
  exact run

theorem subgroup_branch {base : Address} {s : State}
    (here : s.pc = base + 68#64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    let accepted := s.readReg64 .x9 != 0#64
    let t := s.setPC (base + subgroupNext accepted)
    LinkedExecution (imageAt base) s [⟨s.pc, t.pc, s.sp, s.sp, []⟩] t := by
  have target : execute subgroupBranch s = s.setPC (base + subgroupNext (s.readReg64 .x9 != 0#64)) := by
    rw [subgroupBranch, compare_branch_state]
    cases h : s.readReg64 .x9 != 0#64 <;>
      simp [subgroupNext, here, State.advancePC, State.setPC, BitVec.add_assoc]
  have run := branch fragments.2.2.2.2.2.2.1 (.pure (compare_branch_pure false .x9 192))
    here (by decide) loaded live (by rw [target]; exact live)
  have observed : instructionObservation subgroupBranch s =
      ⟨s.pc, (s.setPC (base + subgroupNext (s.readReg64 .x9 != 0#64))).pc, s.sp, s.sp, []⟩ := by
    change (⟨s.pc, (execute subgroupBranch s).pc, s.sp, (execute subgroupBranch s).sp, []⟩ :
      InstructionObservation) = _
    rw [target]
    rfl
  rw [target, observed] at run
  exact run

#print axioms parser_branch
#print axioms subgroup_branch

end Crypto.BlsG2Decode.ARM64
