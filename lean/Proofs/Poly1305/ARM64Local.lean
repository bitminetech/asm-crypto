import Proofs.ARM64.ImportedInterleavingModel

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline

def extraScalar : Arm64.Instr → Bool
  | .addSubCarry .. | .dataProc3 .. | .condSelect .. => true
  | _ => false

def localInstruction (i : Arm64.Instr) : Bool := permittedInstruction i || extraScalar i

def sequential (i : Arm64.Instr) : Bool := sequentialInstruction i || extraScalar i

theorem local_cases {i : Arm64.Instr} (allowed : localInstruction i = true) :
    permittedInstruction i = true ∨ extraScalar i = true := by
  simpa only [localInstruction, Bool.or_eq_true] using allowed

theorem extra_running (i : Arm64.Instr) (valid : extraScalar i = true) (s : Arm64.State) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = s.status := by
  cases i <;> simp only [extraScalar, Bool.false_eq_true] at valid
  all_goals simp only [Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3, Arm64.execCondSelect]
  all_goals repeat' split
  all_goals simp

theorem local_running_before (i : Arm64.Instr) (allowed : localInstruction i = true) (s : Arm64.State)
    (running : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running) : s.status = .Running := by
  rcases local_cases allowed with ordinary | extra
  · exact permitted_running_before i ordinary s running
  · simpa only [extra_running i extra s] using running

theorem linear_pc (i : Arm64.Instr) (linear : sequential i = true) (s : Arm64.State)
    (running : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).pc = s.pc + 4#64 := by
  simp only [sequential, Bool.or_eq_true] at linear
  rcases linear with ordinary | extra
  · exact sequential_pc i ordinary s running
  · cases i <;> simp only [extraScalar, Bool.false_eq_true] at extra
    all_goals simp only [Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3, Arm64.execCondSelect]
    all_goals repeat' split
    all_goals simp

private theorem extra_memory (i : Arm64.Instr) (valid : extraScalar i = true) (s : Arm64.State) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem = s.mem := by
  cases i <;> simp only [extraScalar, Bool.false_eq_true] at valid
  all_goals simp only [Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3, Arm64.execCondSelect]
  all_goals repeat' split
  all_goals simp [Arm64.State.writeReg]

theorem local_codeLoaded (i : Arm64.Instr) (allowed : localInstruction i = true) (s : Arm64.State)
    {image : Arm64.Program} (loaded : image.CodeLoaded s.mem) :
    image.CodeLoaded (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem := by
  rcases local_cases allowed with ordinary | extra
  · exact permitted_codeLoaded i ordinary s loaded
  · simpa only [extra_memory i extra s] using loaded

theorem local_permissions (i : Arm64.Instr) (allowed : localInstruction i = true)
    (s : Arm64.State) (p : BitVec 64) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem.perm p = s.mem.perm p := by
  rcases local_cases allowed with ordinary | extra
  · exact permitted_preserves_permissions i ordinary s p
  · rw [extra_memory i extra s]

theorem local_accesses (i : Arm64.Instr) (s : Arm64.State) (allowed : localInstruction i = true)
    (running : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running) :
    ∀ access ∈ dataAccesses i s, access.Allowed s.mem := by
  rcases local_cases allowed with ordinary | extra
  · exact permitted_accesses_allowed i s ordinary running
  · cases i <;> simp only [extraScalar, Bool.false_eq_true] at extra
    all_goals simp [dataAccesses]

private theorem extra_overlay (i : Arm64.Instr) (valid : extraScalar i = true) (s g : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls i (CPUOverlay s g) =
      CPUOverlay (Arm64.execInstWithSvc Arm64.noSyscalls i s) g := by
  cases i <;> simp only [extraScalar, Bool.false_eq_true] at valid
  case addSubCarry w op rd rn rm =>
    cases w <;> cases op <;>
      simp [Arm64.execInstWithSvc, Arm64.evalAddSub, locality_overlay_write, locality_overlay_read64,
        locality_overlay_read32, locality_overlay_advance, locality_overlay_setPState]
  all_goals simp only [Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3, Arm64.execCondSelect,
    locality_overlay_pc, locality_overlay_read64, locality_overlay_read32, locality_overlay_setPC,
    locality_overlay_write, locality_overlay_write64, locality_overlay_advance, locality_overlay_setPState]
  all_goals rfl

theorem local_interleaving (footprint : BitVec 64 → Prop) (i : Arm64.Instr) (allowed : localInstruction i = true)
    (s t : Arm64.State) (cpu : CPUProjection s = CPUProjection t)
    (same : SameCellsOn footprint s.mem t.mem) (scope : ProtectedAccesses footprint i s)
    (live : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running) :
    CPUProjection (Arm64.execInstWithSvc Arm64.noSyscalls i s) = CPUProjection (Arm64.execInstWithSvc Arm64.noSyscalls i t) ∧
    SameCellsOn footprint (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem (Arm64.execInstWithSvc Arm64.noSyscalls i t).mem ∧
    GlobalTail (Arm64.execInstWithSvc Arm64.noSyscalls i t) = GlobalTail t := by
  rcases local_cases allowed with ordinary | extra
  · obtain ⟨regs, cells, _, _, globals⟩ :=
      permitted_projected_instruction_locality footprint i ordinary s t cpu same scope live
    exact ⟨regs, cells, globals⟩
  let step := Arm64.execInstWithSvc Arm64.noSyscalls i
  have projection (u : Arm64.State) : CPUProjection (step u) = step (CPUProjection u) := by
    unfold CPUProjection step
    rw [extra_overlay i extra]
    congr 1
    cases i <;> simp only [extraScalar, Bool.false_eq_true] at extra
    case addSubCarry w op rd rn rm => cases w <;> cases op <;> rfl
    all_goals rfl
  have globals := congrArg GlobalTail (extra_overlay i extra t t)
  refine ⟨(projection s).trans ((congrArg step cpu).trans (projection t).symm), ?_, ?_⟩
  · simpa only [extra_memory i extra] using same
  · simpa only [locality_overlay_self, locality_global_overlay] using globals

end Crypto.Poly1305.ARM64
