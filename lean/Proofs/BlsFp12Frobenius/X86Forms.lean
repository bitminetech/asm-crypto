import Proofs.BlsFp12Frobenius.X86Halfword
import Proofs.X86_64.FieldReplay

namespace Crypto.BlsFp12Frobenius.X86_64

open X86
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte platformState)
open Crypto.Poly1305.X86_64 (LocalForm localAccesses local_memory_effect localAccesses_overlay)
open Crypto.ARM64.Imported (DataAccess)

inductive WrapperForm : Instr → Prop where
  | common {i} (form : LocalForm i) : WrapperForm i
  | position : WrapperForm positionLoad
  | degree : WrapperForm degreeLoad

def wrapperAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  if i = positionLoad then some [⟨false, (indexOperand 0).addr s (s.rip + 5#64), 2⟩]
  else if i = degreeLoad then some [⟨false, (indexOperand 2).addr s (s.rip + 6#64), 2⟩]
  else localAccesses s i

theorem wrapperAccesses_overlay (s : Cpu) (m : Mem) (i : Instr) :
    wrapperAccesses {s with mem := m} i = wrapperAccesses s i := by
  unfold wrapperAccesses
  split <;> try rfl

private theorem not_position {i : Instr} (form : LocalForm i) : i ≠ positionLoad := by
  intro same
  subst i
  cases form with
  | scalar shape =>
    obtain ⟨shape, equation⟩ := shape
    cases shape <;> cases equation
  | conditional _ _ _ equation => cases equation
  | multiply _ _ equation => cases equation
  | multiplyMemory _ _ _ equation => cases equation
  | multiplyLow _ _ _ _ equation => cases equation

private theorem not_degree {i : Instr} (form : LocalForm i) : i ≠ degreeLoad := by
  intro same
  subst i
  cases form with
  | scalar shape =>
    obtain ⟨shape, equation⟩ := shape
    cases shape <;> cases equation
  | conditional _ _ _ equation => cases equation
  | multiply _ _ equation => cases equation
  | multiplyMemory _ _ _ equation => cases equation
  | multiplyLow _ _ _ _ equation => cases equation

private theorem loads_agree {before after : Mem} {addr : Val}
    (reads : ReadsAgree [⟨false, addr, 2⟩] before after) : load16 after addr = load16 before addr := by
  unfold load16
  apply congrArg₂ BitVec.append
  · exact reads _ ⟨⟨false, addr, 2⟩, by simp, rfl, 1, by change 1 < 2; decide, rfl⟩
  · exact reads _ ⟨⟨false, addr, 2⟩, by simp, rfl, 0, by change 0 < 2; decide, by simp⟩

theorem wrapper_memory_effect (i : Instr) (s : Cpu) (m : Mem) (data : List DataAccess)
    (form : WrapperForm i) (live : s.ms = none) (observed : wrapperAccesses s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (X86.step i s).mem = effect.apply s.mem ∧
      X86.step i {s with mem := m} = {X86.step i s with mem := effect.apply m} := by
  cases form with
  | common checked =>
    rw [wrapperAccesses, if_neg (not_position checked), if_neg (not_degree checked)] at observed
    exact local_memory_effect i s m data checked live observed reads
  | position =>
    have report : data = [⟨false, (indexOperand 0).addr s (s.rip + 5#64), 2⟩] := by
      simpa [wrapperAccesses] using observed.symm
    subst data
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩
    · rw [position_load_step s live]; rfl
    · rw [position_load_step s live, position_load_step ({s with mem := m}) live]
      change {s with regs := s.regs.set .r14 ((load16 m ((indexOperand 0).addr s (s.rip + 5#64))).setWidth 64),
                      rip := s.rip + 5#64, mem := m} = _
      rw [loads_agree reads]
      try rfl
  | degree =>
    have distinct : degreeLoad ≠ positionLoad := by decide +kernel
    have report : data = [⟨false, (indexOperand 2).addr s (s.rip + 6#64), 2⟩] := by
      simpa [wrapperAccesses, distinct] using observed.symm
    subst data
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩
    · rw [degree_load_step s live]; rfl
    · rw [degree_load_step s live, degree_load_step ({s with mem := m}) live]
      change {s with regs := s.regs.set .r15 ((load16 m ((indexOperand 2).addr s (s.rip + 6#64))).setWidth 64),
                      rip := s.rip + 6#64, mem := m} = _
      rw [loads_agree reads]
      try rfl

end Crypto.BlsFp12Frobenius.X86_64
