import Proofs.AES128CTR.X86Linked
import Proofs.X86_64.PlatformFrame

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState scalar_platform_frame)

private theorem ctr_platform_step {i : Instr} (form : CtrLocalForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | scalar known => exact scalar_platform_frame i s known
  | call d shape =>
    subst i
    by_cases target : canonical (s.rip + 5#64 + d) = true
    · rw [step_call_rel _ live target]
      rfl
    · simp [step, Cpu.stopped, live, Cpu.halt, target, platformState]
  | select shape =>
    subst i
    simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, platformState]
  | lastRound shape =>
    subst i
    rw [step_setcc_reg .ne .rdx live]
    rfl
  | complement r shape =>
    subst i
    rw [step_not_reg .q r live]
    rfl

theorem CtrNativeRun.keeps_platform {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (run : CtrNativeRun base authority s events out) : platformState out = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (ctr_platform_step form _ live)

end Crypto.AES128CTR.X86_64
