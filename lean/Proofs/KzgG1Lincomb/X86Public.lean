import Proofs.KzgG1Lincomb.X86Args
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
theorem initStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace initStart s = parentTrace initStart t ∧ (parentTrace initStart s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [initStart_bytes,initStartOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem initStart_grants (live : s.ms = none)
    (g0 : MayWrite a (s.regs.get .rsp)) : DataGrants a initStart s := by
  rw [initStart_bytes]
  refine ⟨⟨[⟨true,s.regs.get .rsp,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem initGuard_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace initGuard s = parentTrace initGuard t ∧ (parentTrace initGuard s).length = 2 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [initGuard_bytes,initGuardOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem initGuard_grants : DataGrants a initGuard s := by
  rw [initGuard_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem convertStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace convertStart s = parentTrace convertStart t ∧ (parentTrace convertStart s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [convertStart_bytes,convertStartOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem convertStart_grants : DataGrants a convertStart s := by
  rw [convertStart_bytes]
  refine ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem convertArgs_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace convertArgs s = parentTrace convertArgs t ∧ (parentTrace convertArgs s).length = 5 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [convertArgs_bytes,convertArgsOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem convertArgs_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .rsp)) : DataGrants a convertArgs s := by
  rw [convertArgs_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨false,s.regs.get .rsp,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem convertNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace convertNext s = parentTrace convertNext t ∧ (parentTrace convertNext s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [convertNext_bytes,convertNextOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem convertNext_grants : DataGrants a convertNext s := by
  rw [convertNext_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem scanStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace scanStart s = parentTrace scanStart t ∧ (parentTrace scanStart s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [scanStart_bytes,scanStartOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem scanStart_grants : DataGrants a scanStart s := by
  rw [scanStart_bytes]
  refine ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem scanWindow_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace scanWindow s = parentTrace scanWindow t ∧ (parentTrace scanWindow s).length = 2 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [scanWindow_bytes,scanWindowOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem scanWindow_grants : DataGrants a scanWindow s := by
  rw [scanWindow_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem scanNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace scanNext s = parentTrace scanNext t ∧ (parentTrace scanNext s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [scanNext_bytes,scanNextOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem scanNext_grants : DataGrants a scanNext s := by
  rw [scanNext_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem scanMore_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace scanMore s = parentTrace scanMore t ∧ (parentTrace scanMore s).length = 2 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [scanMore_bytes,scanMoreOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem scanMore_grants : DataGrants a scanMore s := by
  rw [scanMore_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem scanEnd_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace scanEnd s = parentTrace scanEnd t ∧ (parentTrace scanEnd s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [scanEnd_bytes,scanEndOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem scanEnd_grants : DataGrants a scanEnd s := by
  rw [scanEnd_bytes]
  refine ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem clearStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace clearStart s = parentTrace clearStart t ∧ (parentTrace clearStart s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [clearStart_bytes,clearStartOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem clearStart_grants (live : s.ms = none)
    (g0 : MayWrite a (s.regs.get .rsp + 8#64)) : DataGrants a clearStart s := by
  rw [clearStart_bytes]
  refine ⟨⟨[⟨true,s.regs.get .rsp + 8#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem clearArgs_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace clearArgs s = parentTrace clearArgs t ∧ (parentTrace clearArgs s).length = 4 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [clearArgs_bytes,clearArgsOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem clearArgs_grants : DataGrants a clearArgs s := by
  rw [clearArgs_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem clearNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace clearNext s = parentTrace clearNext t ∧ (parentTrace clearNext s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [clearNext_bytes,clearNextOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,ls,lt]

theorem clearNext_grants : DataGrants a clearNext s := by
  rw [clearNext_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem bucketStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace bucketStart s = parentTrace bucketStart t ∧ (parentTrace bucketStart s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [bucketStart_bytes,bucketStartOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem bucketStart_grants : DataGrants a bucketStart s := by
  rw [bucketStart_bytes]
  refine ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem bucketArgs_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace bucketArgs s = parentTrace bucketArgs t ∧ (parentTrace bucketArgs s).length = 7 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [bucketArgs_bytes,bucketArgsOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem bucketArgs_grants (live : s.ms = none)
    (g0 : MayWrite a (s.regs.get .rsp + 16#64)) : DataGrants a bucketArgs s := by
  rw [bucketArgs_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp + 16#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem bucketCopy_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace bucketCopy s = parentTrace bucketCopy t ∧ (parentTrace bucketCopy s).length = 2 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [bucketCopy_bytes,bucketCopyOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem bucketCopy_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .rsp + 16#64)) : DataGrants a bucketCopy s := by
  rw [bucketCopy_bytes]
  refine ⟨⟨[⟨false,s.regs.get .rsp + 16#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem bucketNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace bucketNext s = parentTrace bucketNext t ∧ (parentTrace bucketNext s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [bucketNext_bytes,bucketNextOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem bucketNext_grants : DataGrants a bucketNext s := by
  rw [bucketNext_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem runningStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace runningStart s = parentTrace runningStart t ∧ (parentTrace runningStart s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [runningStart_bytes,runningStartOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem runningStart_grants : DataGrants a runningStart s := by
  rw [runningStart_bytes]
  refine ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem runningArgs_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace runningArgs s = parentTrace runningArgs t ∧ (parentTrace runningArgs s).length = 6 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [runningArgs_bytes,runningArgsOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem runningArgs_grants (live : s.ms = none)
    (g0 : MayWrite a (s.regs.get .rsp + 16#64)) : DataGrants a runningArgs s := by
  rw [runningArgs_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp + 16#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem partialArgs_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace partialArgs s = parentTrace partialArgs t ∧ (parentTrace partialArgs s).length = 4 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [partialArgs_bytes,partialArgsOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem partialArgs_grants (live : s.ms = none)
    (g0 : MayWrite a (s.regs.get .rsp + 16#64)) : DataGrants a partialArgs s := by
  rw [partialArgs_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp + 16#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem runningNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace runningNext s = parentTrace runningNext t ∧ (parentTrace runningNext s).length = 2 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [runningNext_bytes,runningNextOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem runningNext_grants : DataGrants a runningNext s := by
  rw [runningNext_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem totalArgs_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace totalArgs s = parentTrace totalArgs t ∧ (parentTrace totalArgs s).length = 4 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [totalArgs_bytes,totalArgsOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem totalArgs_grants (live : s.ms = none)
    (g0 : MayWrite a (s.regs.get .rsp + 16#64)) : DataGrants a totalArgs s := by
  rw [totalArgs_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp + 16#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem totalGuard_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace totalGuard s = parentTrace totalGuard t ∧ (parentTrace totalGuard s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [totalGuard_bytes,totalGuardOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem totalGuard_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .rsp + 8#64)) : DataGrants a totalGuard s := by
  rw [totalGuard_bytes]
  refine ⟨⟨[⟨false,s.regs.get .rsp + 8#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem twiceStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace twiceStart s = parentTrace twiceStart t ∧ (parentTrace twiceStart s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [twiceStart_bytes,twiceStartOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem twiceStart_grants : DataGrants a twiceStart s := by
  rw [twiceStart_bytes]
  refine ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem twiceArgs_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace twiceArgs s = parentTrace twiceArgs t ∧ (parentTrace twiceArgs s).length = 4 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [twiceArgs_bytes,twiceArgsOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem twiceArgs_grants (live : s.ms = none)
    (g0 : MayWrite a (s.regs.get .rsp + 16#64)) : DataGrants a twiceArgs s := by
  rw [twiceArgs_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp + 16#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem twiceNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace twiceNext s = parentTrace twiceNext t ∧ (parentTrace twiceNext s).length = 2 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [twiceNext_bytes,twiceNextOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem twiceNext_grants : DataGrants a twiceNext s := by
  rw [twiceNext_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem restart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace restart s = parentTrace restart t ∧ (parentTrace restart s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [restart_bytes,restartOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem restart_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .rsp + 8#64)) : DataGrants a restart s := by
  rw [restart_bytes]
  refine ⟨⟨[⟨false,s.regs.get .rsp + 8#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem success_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace success s = parentTrace success t ∧ (parentTrace success s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [success_bytes,successOps,pc,
    sp,imul_rsi_r15,imul_rdi_r15,imul_rdi_rsi,Scale.toVal,Crypto.P256.ModAdd.X86_64.step_sub_operand,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem success_grants : DataGrants a success s := by
  rw [success_bytes]
  refine ⟨⟨[],rfl,by simp⟩,trivial⟩

#print axioms bucketArgs_public
end Crypto.Kzg.G1Lincomb.X86_64
