import Proofs.SHA512Block.X86SeedUpdateCopy

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline

def copyTested (s : Cpu) := run updateCopyTest s
def copyDataMoved (s : Cpu) := run updateCopyData (copyTested s)
def copyIteration (s : Cpu) := step updateCopyJump (copyDataMoved s)

structure CopyTestView (s out : Cpu) : Prop where
  registers : out.regs = s.regs
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + (if s.regs.get .rcx = 0#64 then 22#64 else 5#64)

theorem copyTest_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 22#64) = true) :
    CopyTestView s (copyTested s) := by
  have branch : copyTested s = step ⟨.jcc .e 17#64, 2⟩
      (step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s) := rfl
  rw [branch, step_test_reg_reg .q .rcx .rcx live]
  rw [step_jcc _ _ (by exact live) (fun _ => by simpa only [BitVec.add_assoc] using target)]
  by_cases empty : s.regs.get .rcx = 0#64 <;> constructor <;>
    simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg, Value.trunc_q,
      live, empty, BitVec.add_assoc]

private theorem copyBack_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 2#64 + (-22#64)) = true) :
    step updateCopyJump s = {s with rip := s.rip + 2#64 + (-22#64)} := by
  change canonical (s.rip + 2#64 + 18446744073709551594#64) = true at target
  simp [updateCopyJump, step, Cpu.stopped, live, Cpu.setRipChecked, target]

structure CopyIterationView (s out : Cpu) : Prop where
  memory : out.mem = s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rbp))
  source : out.regs.get .rbp = s.regs.get .rbp + 1#64
  target : out.regs.get .rdi = s.regs.get .rdi + 1#64
  left : out.regs.get .rcx = s.regs.get .rcx - 1#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  pc : out.rip = s.rip

theorem copyIteration_effect (s : Cpu) (live : s.ms = none) (more : s.regs.get .rcx ≠ 0#64)
    (site : canonical s.rip = true) (exit : canonical (s.rip + 22#64) = true) :
    CopyIterationView s (copyIteration s) := by
  let mid := copyTested s
  let data := copyDataMoved s
  have tested := copyTest_effect s live exit
  have copied := updateCopy_effect mid tested.live
  have moved : data.rip + 2#64 + (-22#64) = s.rip := by
    rw [show data.rip = _ from copied.pc, show mid.rip = _ from tested.pc, if_neg more]
    simp only [BitVec.add_assoc]
    rw [show 5#64 + (15#64 + (2#64 + (-22#64))) = 0#64 from rfl, BitVec.add_zero]
  have back := copyBack_effect data copied.live (moved ▸ site)
  unfold copyIteration
  rw [show step updateCopyJump (copyDataMoved s) = _ from back]
  have regs : mid.regs = s.regs := tested.registers
  have mem : mid.mem = s.mem := tested.memory
  refine ⟨?_, ?_, ?_, ?_, ?_, copied.live, moved⟩
  · rw [show data.mem = _ from copied.memory, mem, regs]
  · rw [show data.regs.get .rbp = _ from copied.source, regs]
  · rw [show data.regs.get .rdi = _ from copied.target, regs]
  · rw [show data.regs.get .rcx = _ from copied.left, regs]
  · rw [show data.regs.get .rsp = _ from copied.stack, regs]

end Crypto.SHA512Block.X86_64
