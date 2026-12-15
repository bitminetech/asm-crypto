import Proofs.BlsFinalExponentiation.X86Linked
import Proofs.BlsFinalExponentiation.X86Arguments

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Crypto.BlsFinalExponentiation.X86_64


open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte platformState)
open Crypto.X86_64.Linked (Family)

inductive WrapperForm (i : Instr) : Prop where
  | scalar (shape : Crypto.X86_64.ScalarLeaf i)
  | call (disp : Val) (eq : i = ⟨.call (.rel disp), 5⟩)

def observed (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .call (.rel _) => some [⟨true, s.regs.get .rsp - 8#64, 8⟩]
  | _ => Crypto.X86_64.dataAccesses i s

private theorem overlay_observed (s : Cpu) (m : Mem) (i : Instr) :
    observed {s with mem := m} i = observed s i := by
  unfold observed
  split <;> rfl

private theorem wrapper_effect {i : Instr} (form : WrapperForm i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (seen : observed s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | scalar shape =>
    have same : observed s i = Crypto.X86_64.dataAccesses i s := by
      obtain ⟨op, len⟩ := i
      obtain ⟨f, eq⟩ := shape
      change op = f.op at eq
      subst op
      cases f <;> rfl
    exact Crypto.X86_64.scalar_memory_effect i s m data shape (same ▸ seen) reads
  | call disp eq =>
    subst i
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live target, step_call_rel (s := {s with mem := m}) _ live target]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      obtain rfl := Option.some.inj seen
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [step, Cpu.stopped, live, Cpu.halt, target, MemoryEffect.apply]
private theorem wrapper_platform {i : Instr} (form : WrapperForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar shape => exact Crypto.X86_64.scalar_platform_frame i s shape
  | call disp eq =>
    subst i
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live target]
      rfl
    · simp [step, Cpu.stopped, live, target, Cpu.halt, platformState]

def wrapperFamily [FeatureProfile] (base : Val) : Family Unit where
  bytes _ := instructions hasADX
  address _ := base
  decoder _ := decodeChunk
  form _ := WrapperForm
  observes _ := observed
  observes_overlay _ := overlay_observed
  memory_effect := wrapper_effect
  platform := wrapper_platform

end Crypto.BlsFinalExponentiation.X86_64
