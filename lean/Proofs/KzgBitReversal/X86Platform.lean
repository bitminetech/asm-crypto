import Proofs.KzgBitReversal.X86ReplayCore
import Proofs.X86_64.PlatformFrame

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState scalar_platform_frame)

private theorem local_platform {i : Instr} (s : Cpu) (form : LocalForm i) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | ordinary known =>
    cases known with
    | scalar scalar => exact scalar_platform_frame i s scalar
    | conditional dst src len same =>
      subst i
      simp [step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, platformState]
    | multiply src len same =>
      subst i
      simp [step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
        Cpu.readOperand, platformState, Flags.mulFlags, Cpu.setMdPair]
    | multiplyMemory ea len unlocked same =>
      subst i
      change platformState (step (Crypto.X86_64.mulOperand (.mem ea) len) s) = platformState s
      rw [Crypto.X86_64.step_multiply_memory s ea len live unlocked]
      rfl
    | multiplyLow dst src imm len same =>
      subst i
      rw [step_imulr _ _ _ _ live (by cases imm <;> decide) rfl]
      rfl
  | scanBit same =>
    subst i
    simp (config := {decide := true}) [bsr, step, Cpu.stopped, live, bitcntEncodable, Cpu.readOperand,
      bitScanStep, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg, platformState, Flags.bitScan]
    split <;> simp

theorem Replay.keeps_platform {bytes : List (Array UInt8)} {base : Val} {rights : Authority}
    {s t : Cpu} {code : List Instr} {events : List Event} (run : Replay bytes base rights s code events t) :
    platformState t = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (local_platform _ form live)

end Crypto.KzgBitReversal.X86_64
