import Proofs.BlsFp12CyclotomicPow.X86Invocation

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte platformState)
open Crypto.X86_64.Linked (Family)

inductive WrapperForm (i : Instr) : Prop where
  | scalar (shape : Crypto.X86_64.ScalarLeaf i)
  | call (disp : Val) (eq : i = ⟨.call (.rel disp), 5⟩)
  | jump (disp : Val) (eq : i = ⟨.jmp (.rel disp), 2⟩)
  | branch (cc : Cc) (disp : Val) (len : Nat) (eq : i = ⟨.jcc cc disp, len⟩)
  | scan (eq : i = scanTop)
  | shift (eq : i = shiftExponent)
  | test (eq : i = lowBit)

def observed (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .bitcnt .. => some []
  | .call (.rel _) => some [⟨true, s.regs.get .rsp - 8#64, 8⟩]
  | _ => Crypto.X86_64.dataAccesses i s

private theorem overlay_observed (s : Cpu) (m : Mem) (i : Instr) :
    observed {s with mem := m} i = observed s i := by
  unfold observed
  split <;> rfl

private theorem branch_effect (s : Cpu) (m : Mem) (cc : Cc) (disp : Val) (n : Nat) (live : s.ms = none) :
    (step ⟨.jcc cc disp, n⟩ s).mem = s.mem ∧
    step ⟨.jcc cc disp, n⟩ {s with mem := m} = {step ⟨.jcc cc disp, n⟩ s with mem := m} := by
  by_cases taken : cc.eval s.flags = true <;>
    by_cases target : canonical (s.rip + BitVec.ofNat 64 n + disp) = true <;>
    simp [step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, taken, target]

private theorem scan_frame (s : Cpu) (m : Mem) (live : s.ms = none) :
    (step scanTop s).mem = s.mem ∧
    step scanTop {s with mem := m} = {step scanTop s with mem := m} := by
  simp (config := {decide := true}) [scanTop, step, Cpu.stopped, live, Cpu.readOperand,
    Cpu.getReg, bitScanStep, Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Cpu.setRip]
  all_goals split <;> simp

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
  | jump disp eq =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_⟩
    by_cases target : canonical (s.rip + 2#64 + disp) = true <;>
      simp [step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, target, MemoryEffect.apply]
  | branch cc disp n eq =>
    subst i
    exact ⟨.none, fun _ h => h.elim, branch_effect s m cc disp n live⟩
  | scan eq =>
    subst i
    exact ⟨.none, fun _ h => h.elim, scan_frame s m live⟩
  | shift eq =>
    subst i
    have memory := (Crypto.X25519.Invert.X86_64.shift_data s live).2.2.2
    refine ⟨.none, fun _ h => h.elim, memory, ?_⟩
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp [shiftExponent, step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand,
        Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, MemoryEffect.apply]
  | test eq =>
    subst i
    have memory := (Crypto.X25519.Invert.X86_64.test_data s live).2.2.2
    refine ⟨.none, fun _ h => h.elim, memory, ?_⟩
    simp [lowBit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, MemoryEffect.apply]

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
  | jump disp eq =>
    subst i
    by_cases target : canonical (s.rip + 2#64 + disp) = true <;>
      simp [step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, target, platformState]
  | branch cc disp n eq =>
    subst i
    by_cases taken : cc.eval s.flags = true <;>
      by_cases target : canonical (s.rip + BitVec.ofNat 64 n + disp) = true <;>
      simp [step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, taken, target, platformState]
  | scan eq =>
    subst i
    simp (config := {decide := true}) [scanTop, step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.getReg, bitScanStep, Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Cpu.setRip, platformState]
    all_goals split <;> simp [Flags.bitScan]
  | shift eq =>
    subst i
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp [shiftExponent, step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand,
        Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, platformState]
    unfold Flags.shiftFlags
    repeat' split <;> rfl
  | test eq =>
    subst i
    simp [lowBit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, platformState, Flags.logic, Flags.fromResult]

def wrapperFamily (base : Val) : Family Unit where
  bytes _ := x86Instructions
  address _ := base
  decoder _ := decodeChunk
  form _ := WrapperForm
  observes _ := observed
  observes_overlay _ := overlay_observed
  memory_effect := wrapper_effect
  platform := wrapper_platform

end Crypto.BlsFp12CyclotomicPow.X86_64
