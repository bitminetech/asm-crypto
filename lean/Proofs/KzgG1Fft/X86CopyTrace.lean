import Proofs.KzgG1Fft.X86Calls
import Proofs.KzgG1Fft.X86CopyWord
import Proofs.KzgG1Fft.X86Indices

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
variable {s t : X86.Cpu}

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt parentTrace)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (step_add_operand)

theorem copy_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none)
    (a : s.regs.get .rcx = t.regs.get .rcx) (b : s.regs.get .rdx = t.regs.get .rdx) :
    parentTrace copy s = parentTrace copy t ∧ (parentTrace copy s).length = 5 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [copy_bytes,copyOps,pc,a,b,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,Scale.toVal, Cpu.writeMem,Cpu.readMem,Regs.get_set_same,Value.writeView_q,
     Value.trunc_q,Flags.addResult,step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,ls,lt]


#print axioms copy_public
end Crypto.Kzg.G1Fft.X86_64
