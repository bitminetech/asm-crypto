import Proofs.X25519Invert.X86Linked
import Proofs.X86_64.PlatformFrame

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState scalar_platform_frame)
open Crypto.Poly1305.X86_64 (LocalForm)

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

private theorem linked_platform {i : Instr} (form : LinkedForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | localInstruction known => exact local_platform s i known live
  | directCall d shape =>
    subst i
    by_cases target : canonical (s.rip + 5#64 + d) = true
    · rw [step_call_rel _ live target]
      rfl
    · simp [step, Cpu.stopped, live, Cpu.halt, target, platformState]
  | variableShift shape =>
    subst i
    have direction (x y : Val) (count : Nat) (cf overflow af : Bool) (f : Flags) :
        (Flags.shiftFlags .shr .q x y count cf overflow af f).df = f.df := rfl
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp [shiftByCL, step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand, Cpu.writeOperand,
        Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, direction, platformState]
  | testByte shape =>
    subst i
    simp [testLowBit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult, platformState]
  | roundBranch shape =>
    subst i
    by_cases taken : Cc.ge.eval s.flags = true <;>
      by_cases target : canonical (s.rip + 2#64 + 18446744073709551544#64) = true <;>
        simp [continueRound, step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, taken, target, platformState]

theorem LinkedReplay.keeps_platform {base : Val} {a : Authority} {s out : Cpu} {events : List Event}
    (run : LinkedReplay base a s events out) : platformState out = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (linked_platform form _ live)

end Crypto.X25519.Invert.X86_64
