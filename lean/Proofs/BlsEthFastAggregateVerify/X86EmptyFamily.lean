import Proofs.BlsEthFastAggregateVerify.X86Publish

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Empty

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte)

def scanHalfword : Instr := ⟨.movx .zero .d .w .rcx (.mem (fromReg .rdx 2)), 4⟩

theorem halfword_observation (s : Cpu) :
    Crypto.BlsFpNeg.X86_64.localAccesses s scanHalfword =
      some [⟨false, s.regs.get .rdx + 2#64, 2⟩] := by
  simp [scanHalfword, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]

theorem halfword_effect (s : Cpu) (live : s.ms = none) :
    step scanHalfword s = {s with
      regs := s.regs.set .rcx (Value.writeView .d (s.regs.get .rcx)
        (Value.zext .w (s.mem.readSize .w (s.regs.get .rdx + 2#64))))
      rip := s.rip + 4#64} := by
  rw [scanHalfword, step_movx_memsrc .zero .d .w .rcx _ live rfl]
  simp [Ea.addr, Ea.offset, fromReg, Cpu.readMem]

theorem halfword_overlay (s : Cpu) (m : Mem) (live : s.ms = none)
    (agree : ReadsAgree [⟨false, s.regs.get .rdx + 2#64, 2⟩] s.mem m) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → ObservedByte [⟨false, s.regs.get .rdx + 2#64, 2⟩] true p) ∧
      (step scanHalfword s).mem = effect.apply s.mem ∧
      step scanHalfword {s with mem := m} = {step scanHalfword s with mem := effect.apply m} := by
  have bytes (i : Nat) (inside : i < 2) :
      m.read (s.regs.get .rdx + 2#64 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.get .rdx + 2#64 + BitVec.ofNat 64 i) :=
    agree _ ⟨_, List.mem_singleton.mpr rfl, rfl, i, inside, rfl⟩
  have read : m.readSize .w (s.regs.get .rdx + 2#64) = s.mem.readSize .w (s.regs.get .rdx + 2#64) :=
    Mem.readN_congr _ _ _ _ bytes
  refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩
  · rw [halfword_effect s live]; rfl
  · rw [halfword_effect {s with mem := m} live, halfword_effect s live]
    simp only [read, MemoryEffect.apply]

theorem halfword_platform (s : Cpu) (live : s.ms = none) :
    Crypto.X86_64.platformState (step scanHalfword s) = Crypto.X86_64.platformState s := by
  rw [halfword_effect s live]
  rfl

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte platformState)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses localAccesses_overlay local_memory_effect)

def flag : Instr := ⟨.setcc .e (.reg .rax),3⟩

def observe (s : Cpu) (i : Instr) := some ((localAccesses s i).getD [])

inductive WrapperForm : Unit → Instr → Prop where
  | localInstruction {i : Instr} (form : LocalForm i) : WrapperForm () i
  | halfword : WrapperForm () scanHalfword
  | flagStep : WrapperForm () flag

theorem supported {i : Instr} (f : LocalForm i) (s : Cpu) :
    observe s i = localAccesses s i := by
  cases f with
  | scalar ok =>
    obtain ⟨form, same⟩ := ok
    rcases i with ⟨op, width⟩
    change op = form.op at same
    subst op
    cases form
    case count => rename_i increment width operand; cases increment <;> rfl
    all_goals rfl
  | negate same => subst i; rfl

theorem WrapperForm.memory {r : Unit} {i : Instr} (form : WrapperForm r i)
    (s : Cpu) (m : Mem) (data : List DataAccess) (live : s.ms = none)
    (observed : observe s i = some data) (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | localInstruction form => exact local_memory_effect i s m data form live ((supported form s).symm.trans observed) reads
  | halfword =>
    rw [observe,halfword_observation,Option.getD_some] at observed
    obtain rfl := Option.some.inj observed
    exact halfword_overlay s m live reads
  | flagStep =>
    rw [flag,step_setcc_reg .e .rax live,step_setcc_reg .e .rax (by exact live)]
    exact ⟨.none,fun _ h => h.elim,rfl,rfl⟩

private theorem WrapperForm.platform {r : Unit} {i : Instr} (form : WrapperForm r i)
    (s : Cpu) (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases form with
  | localInstruction form => exact form.platform s live
  | halfword => exact halfword_platform s live
  | flagStep => rw [flag,step_setcc_reg .e .rax live]; rfl

theorem WrapperForm.next {s : Cpu} {i : Instr} (f : WrapperForm () i) (live : s.ms = none)
    (after : (step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases f with
  | localInstruction form => exact form.next_pc live after linear
  | flagStep => rw [flag,step_setcc_reg .e .rax live]
  | halfword => rw [halfword_effect s live]; rfl

def family (fast : Bool) (base : Val) : Family Unit where
  bytes := fun _ => bytes fast
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := WrapperForm
  observes := fun _ => observe
  observes_overlay _ s m i := by rw [observe,observe,localAccesses_overlay]
  memory_effect := WrapperForm.memory
  platform := WrapperForm.platform

#print axioms halfword_observation
#print axioms halfword_effect
#print axioms halfword_overlay
#print axioms halfword_platform
#print axioms supported
#print axioms WrapperForm.memory
#print axioms WrapperForm.next

end Crypto.BlsEthFastAggregateVerify.X86_64.Empty
