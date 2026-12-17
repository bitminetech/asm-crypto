import Proofs.KzgG1Lincomb.X86CopyWord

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

def MayRead (a : Authority) (v : Val) :=
  ∀ p, DataByte ⟨false,v,8⟩ p → canonical p = true ∧ a.readable p

def MayWrite (a : Authority) (v : Val) :=
  ∀ p, DataByte ⟨true,v,8⟩ p → canonical p = true ∧ a.writable p

variable {a : Authority}

theorem initWord_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none)
    (src : s.regs.get .r11 = t.regs.get .r11)
    (a : s.regs.get .r9 = t.regs.get .r9) (b : s.regs.get .rbx = t.regs.get .rbx) :
    parentTrace initWord s = parentTrace initWord t ∧ (parentTrace initWord s).length = 5 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [initWord_bytes,initWordOps,pc,a,b,src,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,Scale.toVal, Cpu.writeMem,Cpu.readMem,Regs.get_set_same,Value.writeView_q,
     Value.trunc_q,Flags.addResult,step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,ls,lt]


theorem initWord_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .r11 + s.regs.get .r9))
    (g1 : MayWrite a (s.regs.get .rbx + s.regs.get .r9)) : DataGrants a initWord s := by
  rw [initWord_bytes]
  refine ⟨⟨[⟨false,s.regs.get .r11 + s.regs.get .r9,8⟩],?_,?_⟩,⟨[⟨true,s.regs.get .rbx + s.regs.get .r9,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first | exact g0 | exact g1
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem clearWord_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none)
    (src : s.regs.get .r11 = t.regs.get .r11)
    (a : s.regs.get .r9 = t.regs.get .r9) (b : s.regs.get .rdi = t.regs.get .rdi) :
    parentTrace clearWord s = parentTrace clearWord t ∧ (parentTrace clearWord s).length = 5 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [clearWord_bytes,clearWordOps,pc,a,b,src,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,Scale.toVal, Cpu.writeMem,Cpu.readMem,Regs.get_set_same,Value.writeView_q,
     Value.trunc_q,Flags.addResult,step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,ls,lt]


theorem clearWord_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .r11 + s.regs.get .r9))
    (g1 : MayWrite a (s.regs.get .rdi + s.regs.get .r9)) : DataGrants a clearWord s := by
  rw [clearWord_bytes]
  refine ⟨⟨[⟨false,s.regs.get .r11 + s.regs.get .r9,8⟩],?_,?_⟩,⟨[⟨true,s.regs.get .rdi + s.regs.get .r9,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first | exact g0 | exact g1
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem bucketWord_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none)
    (src : s.regs.get .r14 = t.regs.get .r14)
    (a : s.regs.get .r9 = t.regs.get .r9) (b : s.regs.get .rdi = t.regs.get .rdi) :
    parentTrace bucketWord s = parentTrace bucketWord t ∧ (parentTrace bucketWord s).length = 5 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [bucketWord_bytes,bucketWordOps,pc,a,b,src,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,Scale.toVal, Cpu.writeMem,Cpu.readMem,Regs.get_set_same,Value.writeView_q,
     Value.trunc_q,Flags.addResult,step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,ls,lt]


theorem bucketWord_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .r14 + s.regs.get .r9))
    (g1 : MayWrite a (s.regs.get .rdi + s.regs.get .r9)) : DataGrants a bucketWord s := by
  rw [bucketWord_bytes]
  refine ⟨⟨[⟨false,s.regs.get .r14 + s.regs.get .r9,8⟩],?_,?_⟩,⟨[⟨true,s.regs.get .rdi + s.regs.get .r9,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first | exact g0 | exact g1
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

#print axioms bucketWord_public
end Crypto.Kzg.G1Lincomb.X86_64
