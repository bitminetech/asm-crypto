import Proofs.KzgFrPow.X86Linked
import Proofs.X25519Mul.X86Frame

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (platformState Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X25519.Invert.X86_64 (shiftByCL testLowBit)

private theorem ScalarForm.platform {s : Cpu} {i : Instr} {data : List DataAccess}
    (shape : ScalarForm s i data) (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases shape with
  | localInstruction form _ => exact Crypto.X25519.Mul.X86_64.platform_step s i form live
  | multiplication form _ => exact form.platform live
  | directCall disp same _ =>
    subst i
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live target]
      rfl
    · simp [X86.step, Cpu.stopped, live, Cpu.halt, target, platformState]
  | variableShift same _ =>
    subst i
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp [shiftByCL, X86.step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand,
        Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, platformState]
    unfold Flags.shiftFlags
    split <;> simp [Flags.fromResult]
    all_goals split <;> simp [Flags.fromResult]
  | testByte same _ =>
    subst i
    simp [testLowBit, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, platformState, Flags.logic, Flags.fromResult]
  | branch cc disp same _ =>
    subst i
    by_cases taken : cc.eval s.flags = true <;>
      simp [X86.step, Cpu.stopped, live, taken, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, platformState]
    split <;> simp
  | jump disp same _ =>
    subst i
    simp [X86.step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, platformState]
    split <;> simp

def abiPlatform (s : Cpu) := (s.fsBase, s.gsBase, s.mxcsr, s.mmx, s.flags.df)

theorem LinkedForm.platform {s : Cpu} {i : Instr} {data : List DataAccess}
    (form : LinkedForm s i data) (live : s.ms = none) : abiPlatform (step i s) = abiPlatform s := by
  cases form with
  | scalar f =>
    exact congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) (f.platform live)
  | load r ea len eq unlocked _ =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, VMovKind.aligned, abiPlatform, Cpu.setXmm, Cpu.setRip]
  | store r ea len eq unlocked _ =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, VMovKind.aligned, abiPlatform, Cpu.writeMem128,
      Cpu.writeMem, Cpu.setRip]

theorem LinkedReplay.keeps_platform {base : Val} {auth : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay base auth s events t) : abiPlatform t = abiPlatform s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ ih => exact ih.trans (form.platform live)

end Crypto.Kzg.FrPow.X86_64
