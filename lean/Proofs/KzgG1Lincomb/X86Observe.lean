import Proofs.KzgG1Lincomb.X86Digit
import Proofs.KzgG1Lincomb.X86CopyTrace
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
variable {s t : X86.Cpu}

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt parentTrace)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (step_add_operand)

open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64 (DataByte)
open Crypto.Baseline (Authority)

variable {a : Authority}
theorem scanDigit_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none)
    (a : s.regs.get .r13 = t.regs.get .r13) (b : s.regs.get .r15 = t.regs.get .r15)
    (c : s.regs.get .r8 = t.regs.get .r8) :
    parentTrace scanDigit s = parentTrace scanDigit t ∧ (parentTrace scanDigit s).length = 6 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [scanDigit_bytes,scanDigitOps,pc,
    sp,a,b,c,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Flags.shiftCount,Crypto.Poly1305.ARM64.word_add_result,Scale.toVal,step_movx_memsrc,Cpu.readMem,Regs.get_set_same,Value.writeView_q,Value.trunc_q,Flags.addResult,BitVec.add_assoc,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem scanDigit_grants (live : s.ms = none)
    (g1 : canonical ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.regs.get .r8)) = true ∧ a.readable ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.regs.get .r8))) : DataGrants a scanDigit s := by
  have single : ∀ p, DataByte ⟨false,(s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.regs.get .r8),1⟩ p → canonical p = true ∧ a.readable p := by
    rintro p ⟨l,hl,rfl⟩
    change l < 1 at hl
    rw [show l = 0 by omega]
    simpa using g1
  rw [scanDigit_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨false,(s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.regs.get .r8),1⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact single
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Flags.shiftCount,Crypto.Poly1305.ARM64.word_add_result,Scale.toVal,step_movx_memsrc,Cpu.readMem,Regs.get_set_same,Value.writeView_q,Value.trunc_q,Flags.addResult,BitVec.add_assoc,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem bucketDigit_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none)
    (a : s.regs.get .r13 = t.regs.get .r13) (b : s.regs.get .r15 = t.regs.get .r15)
    (c : s.mem.readSize .q (s.regs.get .rsp + 8#64) = t.mem.readSize .q (t.regs.get .rsp + 8#64)) :
    parentTrace bucketDigit s = parentTrace bucketDigit t ∧ (parentTrace bucketDigit s).length = 7 := by
  rw [sp] at c
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [bucketDigit_bytes,bucketDigitOps,pc,
    sp,a,b,c,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Flags.shiftCount,Crypto.Poly1305.ARM64.word_add_result,Scale.toVal,step_movx_memsrc,Cpu.readMem,Regs.get_set_same,Value.writeView_q,Value.trunc_q,Flags.addResult,BitVec.add_assoc,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem bucketDigit_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .rsp + 8#64))
    (g1 : canonical ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .rsp + 8#64))) = true ∧ a.readable ((s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .rsp + 8#64)))) : DataGrants a bucketDigit s := by
  have single : ∀ p, DataByte ⟨false,(s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .rsp + 8#64)),1⟩ p → canonical p = true ∧ a.readable p := by
    rintro p ⟨l,hl,rfl⟩
    change l < 1 at hl
    rw [show l = 0 by omega]
    simpa using g1
  rw [bucketDigit_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨false,s.regs.get .rsp + 8#64,8⟩],?_,?_⟩,⟨[⟨false,(s.regs.get .r15 <<< 5) + (s.regs.get .r13 + s.mem.readSize .q (s.regs.get .rsp + 8#64)),1⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first | exact g0 | exact single
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Flags.shiftCount,Crypto.Poly1305.ARM64.word_add_result,Scale.toVal,step_movx_memsrc,Cpu.readMem,Regs.get_set_same,Value.writeView_q,Value.trunc_q,Flags.addResult,BitVec.add_assoc,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

#print axioms bucketDigit_public
end Crypto.Kzg.G1Lincomb.X86_64
