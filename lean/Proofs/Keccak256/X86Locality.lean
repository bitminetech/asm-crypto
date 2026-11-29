import Proofs.Keccak256.X86Path
import Proofs.X86_64.PlatformFrame

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (LocalInstruction localAccesses local_memory_effect copyByte storeWord
  copyByte_empty copyByte_step storeWord_empty storeWord_step)

private def registerForm (op : Op) : Prop :=
  (∃ r, op = .un .not .q (.reg r)) ∨
    (∃ r n, op = .rot .rol .q (.reg r) (.imm8 n))

private def modeledForm : (i : Instr) → Option (PLift (LocalInstruction i ∨ registerForm i.op))
  | ⟨.mov width dst src, _⟩ => some ⟨Or.inl (.scalar ⟨.mov width dst src, rfl⟩)⟩
  | ⟨.lea width dst src, _⟩ => some ⟨Or.inl (.scalar ⟨.lea width dst src, rfl⟩)⟩
  | ⟨.push .q (.reg r), _⟩ => some ⟨Or.inl (.scalar ⟨.push r, rfl⟩)⟩
  | ⟨.pop .q (.reg r), _⟩ => some ⟨Or.inl (.scalar ⟨.pop r, rfl⟩)⟩
  | ⟨.bin kind width dst src, _⟩ => some ⟨Or.inl (.scalar ⟨.bin kind width dst src, rfl⟩)⟩
  | ⟨.un .inc width dst, _⟩ => some ⟨Or.inl (.scalar ⟨.count true width dst, rfl⟩)⟩
  | ⟨.un .dec width dst, _⟩ => some ⟨Or.inl (.scalar ⟨.count false width dst, rfl⟩)⟩
  | ⟨.jmp (.rel displacement), _⟩ => some ⟨Or.inl (.scalar ⟨.jump displacement, rfl⟩)⟩
  | ⟨.jcc condition displacement, _⟩ => some ⟨Or.inl (.scalar ⟨.branch condition displacement, rfl⟩)⟩
  | ⟨.ret, _⟩ => some ⟨Or.inl (.scalar ⟨.ret, rfl⟩)⟩
  | ⟨.un .not .q (.reg r), _⟩ => some ⟨Or.inr (Or.inl ⟨r, rfl⟩)⟩
  | ⟨.rot .rol .q (.reg r) (.imm8 n), _⟩ => some ⟨Or.inr (Or.inr ⟨r, n, rfl⟩)⟩
  | ⟨.repstrop .rep .movs .b, 2⟩ => some ⟨Or.inl (.copy rfl)⟩
  | ⟨.repstrop .rep .stos .q, 3⟩ => some ⟨Or.inl (.clear rfl)⟩
  | _ => none

def locallyModeled (i : Instr) : Bool := (modeledForm i).isSome

private theorem modeled_form (i : Instr) (known : locallyModeled i = true) :
    LocalInstruction i ∨ registerForm i.op :=
  ((modeledForm i).get known).down

private theorem additional_scalar (op : Op) (len : Nat) (s : Cpu) (other : Mem)
    (shape : (∃ r, op = .un .not .q (.reg r)) ∨
      (∃ r n, op = .rot .rol .q (.reg r) (.imm8 n)))
    (live : s.ms = none) :
    (X86.step ⟨op, len⟩ s).mem = s.mem ∧
    X86.step ⟨op, len⟩ {s with mem := other} = {(X86.step ⟨op, len⟩ s) with mem := other} := by
  rcases shape with ⟨r, rfl⟩ | ⟨r, n, rfl⟩ <;>
    simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.halt] <;>
    repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem modeled_accesses (i : Instr) (s : Cpu) (known : locallyModeled i = true) :
    ∃ accesses, localAccesses s i = some accesses := by
  rcases modeled_form i known with form | ⟨r, op⟩ | ⟨r, n, op⟩
  · cases form with
    | scalar leaf => rw [Crypto.HMACSHA256.X86_64.scalar_accesses leaf]; exact scalar_accesses_defined i s leaf
    | call _ eq | copy eq | clear eq | select eq => subst i; exact ⟨_, rfl⟩
  · rcases i with ⟨operation, len⟩
    change operation = _ at op
    subst operation
    exact ⟨[], rfl⟩
  · rcases i with ⟨operation, len⟩
    change operation = _ at op
    subst operation
    exact ⟨[], rfl⟩

theorem modeled_memory_effect (i : Instr) (s : Cpu) (other : Mem) (accesses : List DataAccess)
    (known : locallyModeled i = true) (live : s.ms = none) (direction : s.flags.df = false)
    (data : localAccesses s i = some accesses) (reads : ReadsAgree accesses s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte accesses true p) ∧
      (X86.step i s).mem = effect.apply s.mem ∧
      X86.step i {s with mem := other} = {(X86.step i s) with mem := effect.apply other} := by
  rcases modeled_form i known with form | additional
  · exact local_memory_effect i s other accesses form live direction data reads
  · rcases i with ⟨op, len⟩
    obtain ⟨mem, overlay⟩ := additional_scalar op len s other additional live
    exact ⟨.none, fun _ h => h.elim, mem, overlay⟩

theorem modeled_platform (i : Instr) (s : Cpu) (known : locallyModeled i = true)
    (live : s.ms = none) (direction : s.flags.df = false) :
    platformState (X86.step i s) = platformState s := by
  rcases modeled_form i known with form | ⟨r, shape⟩ | ⟨r, n, shape⟩
  · cases form with
    | scalar leaf => exact scalar_platform_frame i s leaf
    | copy same =>
      subst i
      by_cases empty : s.regs.get .rcx = 0
      · rw [copyByte_empty s live empty]; rfl
      · rw [copyByte_step s live direction empty]; rfl
    | clear same =>
      subst i
      by_cases empty : s.regs.get .rcx = 0
      · rw [storeWord_empty s live empty]; rfl
      · rw [storeWord_step s live direction empty]; rfl
    | call disp same =>
      subst i
      exact Bool.noConfusion known
    | select same =>
      subst i
      exact Bool.noConfusion known
  · rcases i with ⟨op, len⟩
    change op = _ at shape
    subst op
    simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, platformState]
  · rcases i with ⟨op, len⟩
    change op = _ at shape
    subst op
    simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, platformState]
    repeat' split
    all_goals simp [Flags.rotFlags, Cpu.undefBit]

end Crypto.Keccak256.X86_64
