import Proofs.Ed25519PublicKey.X86LinkedReplay

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (platformState MemoryEffect scalar_platform_frame ReadsAgree ObservedByte)
open Crypto.Poly1305.X86_64 (LocalForm localAccesses local_memory_effect)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess)

def SafeEffect (s : Cpu) (i : Instr) (data : List DataAccess) : Prop :=
  platformState (step i s) = platformState s ∧
  ∀ m, ReadsAgree data s.mem m →
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {step i s with mem := effect.apply m}

private theorem local_platform (s : Cpu) (i : Instr) (form : LocalForm i) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar known => exact scalar_platform_frame i s known
  | conditional d r n h | multiply r n h =>
    subst i
    simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setMdPair, Flags.mulFlags, platformState]
  | multiplyMemory ea len unlocked same =>
    subst i
    change platformState (step (Crypto.X86_64.mulOperand (.mem ea) len) s) = platformState s
    rw [Crypto.X86_64.step_multiply_memory s ea len live unlocked]
    rfl
  | multiplyLow d r imm n h =>
    subst i
    cases imm <;>
      simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
        Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, imulrEncodable, Flags.mulFlags, platformState]

private theorem local_effect {s : Cpu} {i : Instr} {data : List DataAccess}
    (form : LocalForm i) (live : s.ms = none) (seen : localAccesses s i = some data) :
    SafeEffect s i data :=
  ⟨local_platform s i form live, fun m same => local_memory_effect i s m data form live seen same⟩

private theorem direct_effect (s : Cpu) (disp : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + disp) = true) :
    SafeEffect s ⟨.call (.rel disp), 5⟩ [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
  refine ⟨?_, ?_⟩
  · rw [step_call_rel _ live target]
    rfl
  intro m _
  rw [step_call_rel _ live target, step_call_rel (s := {s with mem := m}) _ live target]
  exact ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64),
    fun _ hit => ⟨_, List.mem_singleton_self _, rfl, hit⟩, rfl, rfl⟩

private theorem call_ready (s : Cpu) (disp : Val) (out : (step (seedCall disp) s).ms = none) :
    s.ms = none ∧ canonical (s.rip + 5#64 + disp) = true := by
  have live : s.ms = none := by
    cases hs : s.ms with
    | none => rfl
    | some _ => simp [seedCall, step, Cpu.stopped, hs] at out
  refine ⟨live, ?_⟩
  cases h : canonical (s.rip + 5#64 + disp) with
  | true => rfl
  | false => simp [seedCall, step, Cpu.stopped, live, h, Op.lockIllegal, Cpu.halt] at out

private theorem control_effect (s : Cpu) (i : Instr) (live : s.ms = none) (control : PointControlForm i) :
    SafeEffect s i [] := by
  have unchanged (m : Mem) : step i {s with mem := m} = {step i s with mem := m} := by
    cases control <;>
      simp [mulScalarShift, mulNegMask, step, Cpu.stopped, live, wellFormed2,
        Op.lockIllegal, Operand.isMem, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
        Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.undefBit] <;>
      (split <;> simp_all)
  have frame : (step i s).mem = s.mem := by
    cases control <;>
      simp [mulScalarShift, mulNegMask, step, Cpu.stopped, live, wellFormed2,
        Op.lockIllegal, Operand.isMem, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
        Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.undefBit] <;>
      (split <;> simp_all)
  refine ⟨?_, fun m _ => ⟨.none, fun _ h => h.elim, frame, unchanged m⟩⟩
  cases control <;>
    simp [mulScalarShift, mulNegMask, step, Cpu.stopped, live, wellFormed2,
      Op.lockIllegal, Operand.isMem, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.undefBit, platformState] <;>
    try (split <;> simp_all)
  all_goals first | rfl | (unfold Flags.shiftFlags; repeat' split; all_goals rfl) | (unfold Flags.neg; rfl)

theorem LinkedForm.effects {s : Cpu} {i : Instr} {data} (form : LinkedForm s i data) :
    SafeEffect s i data := by
  cases form with
  | scalar live localForm seen =>
    exact ⟨localForm.platform s live, fun m same =>
      Crypto.BlsFpNeg.X86_64.local_memory_effect i s m _ localForm live seen same⟩
  | field live localForm seen =>
    exact ⟨localForm.platform s live, fun m same =>
      Crypto.Ed25519.Freeze.X86_64.local_memory_effect i s m _ localForm live seen same⟩
  | multiply live localForm seen => exact local_effect localForm live seen
  | control live bound => exact control_effect s i live bound
  | direct disp live => exact direct_effect s disp (call_ready s disp live).1 (call_ready s disp live).2

theorem LinkedForm.running {s : Cpu} {i : Instr} {data} (form : LinkedForm s i data) : s.ms = none := by
  cases form with
  | scalar live | field live | multiply live | control live => exact live
  | direct disp live => exact (call_ready s disp live).1

theorem LinkedForm.withMemory {s : Cpu} {i : Instr} {data} (form : LinkedForm s i data) (m : Mem) :
    LinkedForm {s with mem := m} i data := by
  cases form with
  | scalar live localForm seen =>
    exact .scalar live localForm ((Crypto.BlsFpNeg.X86_64.localAccesses_overlay s m i).trans seen)
  | field live localForm seen =>
    exact .field live localForm ((Crypto.Ed25519.Freeze.X86_64.localAccesses_overlay s m i).trans seen)
  | multiply live localForm seen =>
    exact .multiply live localForm ((Crypto.Poly1305.X86_64.localAccesses_overlay s m i).trans seen)
  | control live bound => exact .control live bound
  | direct disp called =>
    have ready := call_ready s disp called
    apply LinkedForm.direct disp
    rw [show seedCall disp = ⟨.call (.rel disp), 5⟩ from rfl,
      step_call_rel (s := {s with mem := m}) _ ready.1 ready.2]
    exact ready.1

end Crypto.Ed25519.PublicKey.X86_64
