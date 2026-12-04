import Proofs.Ed25519Freeze.X86Code
import Proofs.Poly1305.X86LeafPath
import Proofs.X86_64.PlatformFrame
import X86.Effects

namespace Crypto.Ed25519.Freeze.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarLeaf ScalarForm MemoryEffect ReadsAgree ObservedByte
  dataAccesses scalar_memory_effect platformState scalar_platform_frame)

inductive LocalForm (i : Instr) : Prop
  | scalar (form : ScalarLeaf i)
  | reset (r : GPR) (same : i = btr63 r)
  | multiply (same : i = ⟨.imulr .q .rax (.reg .rax) (some 19), 4⟩)
  | conditional (d r : GPR) (same : i = ⟨.cmov .b .q d (.reg r), 4⟩)

def localAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .bit .btr .q (.reg _ false) (.imm _) | .imulr .q _ (.reg _ false) (some _)
  | .cmov .b .q _ (.reg _ false) => some []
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
      cases f <;> rfl
    exact scalar_memory_effect i s m data form (access ▸ observed) reads
  | reset r same | multiply same | conditional d r same =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [btr63, step, Cpu.stopped, live, Cpu.readOperand,
        Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
        MemoryEffect.apply]

theorem LocalForm.next_pc {s : Cpu} {i : Instr} (form : LocalForm i) (live : s.ms = none)
    (after : (step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | scalar known => exact Crypto.X86_64.linear_pc known live after linear
  | reset r same | multiply same | conditional d r same =>
    subst i
    simp (config := {decide := true}) [btr63, step, Cpu.stopped, live, Cpu.getReg,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

theorem LocalForm.platform {i : Instr} (form : LocalForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar known => exact scalar_platform_frame _ s known
  | reset r same | multiply same | conditional d r same =>
    subst i
    simp (config := {decide := true}) [btr63, step, Cpu.stopped, live, Cpu.getReg,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      platformState, Flags.mulFlags]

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

private def supported (i : Instr) : Bool :=
  (scalarShape i.op).isSome ||
  match i with
  | ⟨.bit .btr .q (.reg r false) (.imm _), _⟩ => decide (i = btr63 r)
  | ⟨.imulr .., _⟩ => decide (i = ⟨.imulr .q .rax (.reg .rax) (some 19), 4⟩)
  | ⟨.cmov .b .q d (.reg r false), _⟩ => decide (i = ⟨.cmov .b .q d (.reg r), 4⟩)
  | _ => false

set_option maxRecDepth 8192 in
theorem local_form (i : Instr) (member : i ∈ program) : LocalForm i := by
  have checked : program.all supported = true := by decide +kernel
  have good := List.all_eq_true.mp checked i member
  simp only [supported, Bool.or_eq_true, Option.isSome_iff_exists] at good
  rcases good with ⟨_, f⟩ | extra
  · exact .scalar (scalar_sound f)
  · split at extra <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at extra
    · exact .reset _ extra
    · exact .multiply extra
    · exact .conditional _ _ extra

end Crypto.Ed25519.Freeze.X86_64
