import Proofs.BlsFpNeg.X86StandardCode
import Proofs.Poly1305.X86LeafPath
import Proofs.X86_64.PlatformFrame
import X86.Effects

namespace Crypto.BlsFpNeg.X86_64.Standard

open Crypto.BlsFpNeg

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarLeaf ScalarForm MemoryEffect ReadsAgree ObservedByte
  dataAccesses scalar_memory_effect platformState scalar_platform_frame)

inductive LocalForm (i : Instr) : Prop
  | scalar (form : ScalarLeaf i)
  | negate (same : i = ⟨.un .neg .q (.reg .rax), 3⟩)

def localAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .un .neg .q (.reg .rax false) => some []
  | _ => Crypto.Poly1305.X86_64.localAccesses s i

theorem localAccesses_overlay (s : Cpu) (m : Mem) (i : Instr) :
    localAccesses {s with mem := m} i = localAccesses s i := by
  unfold localAccesses
  split <;> rfl

theorem local_memory_effect (i : Instr) (s : Cpu) (m : Mem) (data : List DataAccess)
    (form : LocalForm i) (live : s.ms = none) (observed : localAccesses s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | scalar form =>
    have access : localAccesses s i = dataAccesses i s := by
      rcases i with ⟨op, size⟩
      obtain ⟨f, eq⟩ := form
      change op = f.op at eq
      subst op
      cases f <;> try rfl
      case count increment sz dst => cases increment <;> rfl
    exact scalar_memory_effect i s m data form (access ▸ observed) reads
  | negate same =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [step_neg_reg, Live, live, Operand.locked, Cpu.readOperand,
        Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
        MemoryEffect.apply]

theorem LocalForm.next_pc {s : Cpu} {i : Instr} (form : LocalForm i) (live : s.ms = none)
    (after : (step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | scalar known => exact Crypto.X86_64.linear_pc known live after linear
  | negate same =>
    subst i
    simp (config := {decide := true}) [step_neg_reg, Live, live, Operand.locked, Cpu.getReg,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

theorem LocalForm.platform {i : Instr} (form : LocalForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar known => exact scalar_platform_frame _ s known
  | negate same =>
    subst i
    simp (config := {decide := true}) [step_neg_reg, Live, live, Operand.locked, Cpu.getReg,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      platformState, Flags.neg, Flags.fromResult]

private def scalarShape : Op → Option ScalarForm
  | .mov sz dst src => some (.mov sz dst src)
  | .bin k sz dst src => some (.bin k sz dst src)
  | .shift .shr sz dst (.imm8 n) => some (.shr sz dst n)
  | .ret => some .ret
  | _ => none

private theorem scalar_sound {i : Instr} {f : ScalarForm} (h : scalarShape i.op = some f) : ScalarLeaf i := by
  refine ⟨f, ?_⟩
  unfold scalarShape at h
  split at h <;> simp_all [ScalarForm.op]
  all_goals (subst f; rfl)

def supported (i : Instr) : Bool :=
  (scalarShape i.op).isSome ||
  match i with
  | ⟨.un .neg .q (.reg .rax false), _⟩ => decide (i = ⟨.un .neg .q (.reg .rax), 3⟩)
  | _ => false

theorem local_form_of {i : Instr} (good : supported i = true) : LocalForm i := by
  simp only [supported, Bool.or_eq_true, Option.isSome_iff_exists] at good
  rcases good with ⟨_, f⟩ | extra
  · exact .scalar (scalar_sound f)
  · split at extra <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at extra
    · exact .negate extra

set_option maxRecDepth 8192 in
theorem local_form (i : Instr) (member : i ∈ program) : LocalForm i := by
  have checked : program.all supported = true := by decide +kernel
  exact local_form_of (List.all_eq_true.mp checked i member)

end Crypto.BlsFpNeg.X86_64.Standard
