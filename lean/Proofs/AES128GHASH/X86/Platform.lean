import Proofs.AES128GHASH.X86.Fragments

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event platformState scalar_platform_frame)
open Crypto.HMACSHA256.X86_64 (copyByte_empty copyByte_step storeWord_empty storeWord_step)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
set_option linter.unusedSimpArgs false in
theorem LocalForm.platform {i : Instr} (form : LocalForm i) (s : Cpu) (live : s.ms = none) (direction : s.flags.df = false) :
    platformState (X86.step i s) = platformState s := by
  cases form with
  | common form =>
    cases form with
    | scalar shape => exact scalar_platform_frame i s shape
    | call disp shape =>
      subst i
      by_cases target : canonical (s.rip + 5#64 + disp) = true
      · rw [step_call_rel _ live target]; rfl
      · simp [X86.step, Cpu.stopped, live, Cpu.halt, target, platformState]
    | copy shape =>
      subst i
      by_cases empty : s.regs.get .rcx = 0
      · rw [copyByte_empty s live empty]; rfl
      · rw [copyByte_step s live direction empty]; rfl
    | clear shape =>
      subst i
      by_cases empty : s.regs.get .rcx = 0
      · rw [storeWord_empty s live empty]; rfl
      · rw [storeWord_step s live direction empty]; rfl
    | select shape =>
      subst i
      simp [X86.step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, platformState]
  | sar same | neg same | shld same | shrd same =>
    subst i
    simp (config := {decide := true}) [X86.step, Cpu.stopped, live,
      Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm, dshiftEncodable, dshiftMemUndefined,
      Flags.shiftCount, Flags.dshiftRes, Flags.subResult, Value.trunc_q, Size.bits, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Flags.logic, Flags.fromResult, Flags.neg, Flags.sub, platformState] <;> rfl

theorem Replay.keeps_platform {base : Val} {authority : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay base authority s ops events out) : platformState out = platformState s := by
  induction path with
  | nil => rfl
  | step live direction _ form _ _ _ ih => exact ih.trans (form.platform _ live direction)

#print axioms Replay.keeps_platform
end AES128GHASH.X86_64
