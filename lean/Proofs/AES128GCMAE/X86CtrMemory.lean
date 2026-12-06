import Proofs.AES128CTR.X86Linked

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ObservedByte ReadsAgree scalar_memory_effect)
open Crypto.AES128CTR.X86_64 (CtrLocalForm ctrAccesses ctr_scalar_accesses)

theorem ctr_memory_effect {i : Instr} (form : CtrLocalForm i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (seen : ctrAccesses s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | scalar known => exact scalar_memory_effect i s m data known (ctr_scalar_accesses known ▸ seen) reads
  | call d shape =>
    subst i
    by_cases canonicalTarget : canonical (s.rip + 5#64 + d) = true
    · rw [step_call_rel (s := s) _ live canonicalTarget, step_call_rel (s := {s with mem := m}) _ live canonicalTarget]
      refine ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64), ?_, rfl, rfl⟩
      intro p hit
      change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at seen
      obtain rfl := Option.some.inj seen
      exact ⟨_, List.mem_singleton_self _, rfl, hit⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [step, Cpu.stopped, live, Cpu.halt, canonicalTarget, MemoryEffect.apply]
  | select shape =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [step, Cpu.stopped, live, MemoryEffect.apply, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip]
  | lastRound shape =>
    subst i
    rw [step_setcc_reg .ne .rdx live, step_setcc_reg .ne .rdx (by exact live)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  | complement r shape =>
    subst i
    rw [step_not_reg .q r live, step_not_reg .q r (by exact live)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩

end Crypto.AES128GCMAE.X86_64
