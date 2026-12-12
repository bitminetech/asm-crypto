import Proofs.KzgDomain.Qualified.X86Wrapper
import Proofs.X86_64.LinkedExecution

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ScalarLeaf MemoryEffect ReadsAgree ObservedByte scalar_memory_effect platformState scalar_platform_frame)
open Crypto.HMACSHA256.X86_64 (localAccesses scalar_accesses localAccesses_overlay)
open Crypto.X86_64.Linked (Family LinkedReplay)

inductive WrapperForm : Instr → Prop where
  | scalar {i : Instr} : ScalarLeaf i → WrapperForm i
  | call (disp : Val) : WrapperForm ⟨.call (.rel disp), 5⟩

private theorem WrapperForm.memory_effect {i : Instr} (kind : WrapperForm i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (observed : localAccesses s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases kind with
  | scalar known => exact scalar_memory_effect i s m data known (scalar_accesses known ▸ observed) reads
  | call displacement =>
    by_cases target : canonical (s.rip + 5#64 + displacement) = true
    · rw [step_call_rel (s := s) _ live target, step_call_rel (s := {s with mem := m}) _ live target]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at observed
      obtain rfl := Option.some.inj observed
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [X86.step, Cpu.stopped, live, Cpu.halt, target, MemoryEffect.apply]

private theorem WrapperForm.platform {i : Instr} (kind : WrapperForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases kind with
  | scalar known => exact scalar_platform_frame _ s known
  | call displacement =>
    by_cases target : canonical (s.rip + 5#64 + displacement) = true
    · rw [step_call_rel _ live target]
      rfl
    · simp [X86.step, Cpu.stopped, live, Cpu.halt, target, platformState]

def family (profile : Profile) (base : Val) : Family Unit where
  bytes _ := profile.bytes
  address _ := base
  decoder _ := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.decodeChunk
  form _ := WrapperForm
  observes _ := localAccesses
  observes_overlay _ := localAccesses_overlay
  memory_effect := WrapperForm.memory_effect
  platform := WrapperForm.platform

end Crypto.Kzg.Domain.Qualified.X86_64
