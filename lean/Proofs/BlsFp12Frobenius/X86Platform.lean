import Proofs.BlsFp12Frobenius.X86Linked
import Proofs.X86_64.PlatformFrame

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (platformState scalar_platform_frame Event)

set_option maxRecDepth 12000 in
theorem WrapperForm.platform {i : Instr} (form : WrapperForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | position => rw [position_load_step s live]; rfl
  | degree => rw [degree_load_step s live]; rfl
  | common localForm =>
    cases localForm with
    | scalar shape => exact scalar_platform_frame i s shape
    | conditional d r n h =>
      subst i
      simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand, Cpu.setReg, Cpu.setRip, platformState]
    | multiply r n h =>
      subst i
      simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.undefBit, Cpu.setMdPair, Flags.mulFlags, platformState]
    | multiplyLow d r imm n h =>
      subst i
      cases imm <;>
        simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
          Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, imulrEncodable, Flags.mulFlags, platformState]
    | multiplyMemory ea len unlocked same =>
      subst i
      change platformState (step (Crypto.X86_64.mulOperand (.mem ea) len) s) = platformState s
      rw [Crypto.X86_64.step_multiply_memory s ea len live unlocked]
      rfl

theorem Replay.platform {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)}
    {base : Val} {authority : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay decoder bytes base authority s ops events out) :
    platformState out = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (form.platform _ live)

theorem Path.platform {base : Val} {a : Authority} {s out : Cpu} {events : List Event}
    (run : Path base a s events out) : platformState out = platformState s := by
  induction run with
  | nil => rfl
  | localSegment front _ ih => exact ih.trans front.platform
  | call _ _ _ _ _ _ _ ih => exact ih
  | negate front _ ih => exact ih.trans (BlsFpNeg.X86_64.Standard.ActualRules.Replay.keeps_platform front)
  | multiply _ front _ ih => exact ih.trans front.keeps_platform

end Crypto.BlsFp12Frobenius.X86_64
