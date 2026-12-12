import Proofs.KzgRootsOfUnity.Qualified.X86Linked
import Proofs.KzgFrPow.X86Platform
import Proofs.X25519Mul.X86Frame

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (platformState Event)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X25519.Invert.X86_64 (shiftByCL testLowBit)

private theorem RootPure.platform {i : Instr} (form : RootPure i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scan =>
    simp (config := {decide := true}) [bsr, X86.step, bitcntEncodable, Cpu.stopped, live, Cpu.readOperand,
      Cpu.getReg, Value.trunc_q, bitScanStep, Cpu.undefBit, Cpu.undefVal, Cpu.setFlags, Cpu.setReg,
      Cpu.setRip, Value.writeView_q, Value.isZero, platformState]
    split <;> simp [Flags.bitScan, Flags.fromResult]
  | window d src =>
    have wide : ¬64 < Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) := by
      change ¬64 < (((Value.trunc .b (s.regs.get .rcx)).setWidth 8).toNat % 64)
      omega
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp (config := {decide := true}) [shrd, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Operand.isImm, dshiftEncodable, dshiftMemUndefined, Cpu.readOperand, Cpu.getReg, zero, wide,
        Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, platformState]
    unfold Flags.dshiftFlags
    split <;> simp [Flags.fromResult]
  | top =>
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp (config := {decide := true}) [shrTop, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
        Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, zero, platformState]
    unfold Flags.shiftFlags
    split <;> simp [Flags.fromResult]
    all_goals split <;> simp [Flags.fromResult]

  | scale =>
    simp (config := {decide := true}) [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, platformState]
    unfold Flags.shiftFlags
    split <;> simp [Flags.fromResult]
    all_goals split <;> simp [Flags.fromResult]

private theorem RootForm.platform {s : Cpu} {i : Instr} {data : List DataAccess}
    (shape : RootForm s i data) (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases shape with
  | pure form _ => exact form.platform s live
  | generator form _ => exact form.platform s live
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

theorem LinkedForm.platform {s : Cpu} {i : Instr} {data : List DataAccess}
    (shape : LinkedForm s i data) (live : s.ms = none) : abiPlatform (step i s) = abiPlatform s := by
  cases shape with
  | root form =>
    exact congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) (form.platform live)
  | power form => exact form.platform live

theorem LinkedReplay.keeps_platform {base : Val} {auth : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay base auth s events t) : abiPlatform t = abiPlatform s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ ih => exact ih.trans (form.platform live)

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
