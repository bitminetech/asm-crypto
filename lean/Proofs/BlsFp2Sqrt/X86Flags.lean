import Proofs.BlsFp2Sqrt.X86RootStore

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86
open Crypto.ChaCha20.X86_64 (execute)

def squareTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def setSquare (r : GPR) : Instr := ⟨.setcc .e (.reg r), 4⟩
def testResult (r : GPR) : Instr := ⟨.bin .test .b (.reg r) (.reg r), 3⟩

set_option maxRecDepth 16000 in
theorem flag_code :
    CodePacket 159 [squareTest, setSquare .r12] ∧
    CodePacket 417 [squareTest, setSquare .r13] ∧
    CodePacket 479 [testResult .r12, ⟨.jcc .e 204#64, 6⟩] ∧
    CodePacket 488 [testResult .r13] :=
  ⟨checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel), checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel),
    checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel), checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)⟩

theorem square_test (s : Cpu) (live : s.ms = none) :
    step squareTest s = { s with
      flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
      oracle := s.oracle.draw.2
      rip := s.rip + 3#64 } := by
  simp [squareTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.trunc_q]

private theorem low_write (old : Val) (flag : Bool) :
    Value.trunc .b (Value.writeView .b old (if flag then 1 else 0)) = if flag then 1 else 0 := by
  cases flag <;> simp [Value.writeView, Value.trunc, Size.mask, Size.bits] <;> bv_kernel

theorem equality_byte (s : Cpu) (r : GPR) (live : s.ms = none) :
    Value.trunc .b ((execute [squareTest, setSquare r] s).regs.get r) =
      if s.regs.get .rax = 0 then 1 else 0 := by
  have active : (step squareTest s).ms = none := (congrArg Cpu.ms (square_test s live)).trans live
  change Value.trunc .b ((step (setSquare r) (step squareTest s)).regs.get r) = _
  rw [setSquare, step_setcc_reg .e r active, Regs.get_set_same, low_write, square_test s live]
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]

theorem test_flag (s : Cpu) (r : GPR) (live : s.ms = none) :
    (step (testResult r) s).flags.zf = (Value.trunc .b (s.regs.get r) == 0#64) := by
  have truncId (v : Val) : Value.trunc .b (Value.trunc .b v) = Value.trunc .b v := by
    unfold Value.trunc
    rw [BitVec.and_assoc, BitVec.and_self]
  simp [testResult, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Flags.logic, Flags.fromResult,
    Value.isZero, truncId]

end Crypto.BlsFp2Sqrt.X86_64
