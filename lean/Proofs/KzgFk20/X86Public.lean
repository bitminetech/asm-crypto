import Proofs.KzgFk20.X86Args
import Proofs.KzgFk20.X86Control
import Proofs.KzgFk20.X86Replay

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
variable {s t : X86.Cpu}

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt parentTrace)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (step_add_operand)

open Crypto.X86_64 (DataByte)
open Crypto.Baseline (Authority)

def MayRead (a : Authority) (v : Val) :=
  ∀ p, DataByte ⟨false,v,8⟩ p → canonical p = true ∧ a.readable p

def MayWrite (a : Authority) (v : Val) :=
  ∀ p, DataByte ⟨true,v,8⟩ p → canonical p = true ∧ a.writable p

variable {a : Authority}


theorem shiftStart_grants : Grants a shiftStart s := by
  rw [shiftStart_bytes] <;>
  exact ⟨⟨[],rfl,by simp⟩,trivial⟩


theorem shiftStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace shiftStart s = parentTrace shiftStart t ∧ (parentTrace shiftStart s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [shiftStart_bytes,shiftStartOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,cmpCount,product_rdi_r15_144,product_rsi_r15_48]


theorem padStart_grants : Grants a padStart s := by
  rw [padStart_bytes] <;>
  exact ⟨⟨[],rfl,by simp⟩,trivial⟩


theorem padStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace padStart s = parentTrace padStart t ∧ (parentTrace padStart s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [padStart_bytes,padStartOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,cmpCount,product_rdi_r15_144,product_rsi_r15_48]


theorem proofStart_grants : Grants a proofStart s := by
  rw [proofStart_bytes] <;>
  exact ⟨⟨[],rfl,by simp⟩,trivial⟩


theorem proofStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace proofStart s = parentTrace proofStart t ∧ (parentTrace proofStart s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [proofStart_bytes,proofStartOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,cmpCount,product_rdi_r15_144,product_rsi_r15_48]


theorem linearNext_grants : Grants a linearNext s := by
  rw [linearNext_bytes] <;>
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩


theorem linearNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace linearNext s = parentTrace linearNext t ∧ (parentTrace linearNext s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [linearNext_bytes,linearNextOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,cmpCount,product_rdi_r15_144,product_rsi_r15_48]


theorem padNext_grants : Grants a padNext s := by
  rw [padNext_bytes] <;>
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩


theorem padNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace padNext s = parentTrace padNext t ∧ (parentTrace padNext s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [padNext_bytes,padNextOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,cmpCount,product_rdi_r15_144,product_rsi_r15_48]


theorem compressNext_grants : Grants a compressNext s := by
  rw [compressNext_bytes] <;>
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩


theorem compressNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace compressNext s = parentTrace compressNext t ∧ (parentTrace compressNext s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [compressNext_bytes,compressNextOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,cmpCount,product_rdi_r15_144,product_rsi_r15_48]


theorem rootsArgs_grants (adx : Bool) : Grants a (rootsArgs adx) s := by
  cases adx <;>
  rw [rootsArgs_bytes] <;>
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩


theorem rootsArgs_public (adx : Bool) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace (rootsArgs adx) s = parentTrace (rootsArgs adx) t ∧ (parentTrace (rootsArgs adx) s).length = 3 := by
  cases adx <;> simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [rootsArgs_bytes,rootsArgsOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,cmpCount,product_rdi_r15_144,product_rsi_r15_48]


theorem fftArgs_grants (adx : Bool) : Grants a (fftArgs adx) s := by
  cases adx <;>
  rw [fftArgs_bytes] <;>
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩


theorem fftArgs_public (adx : Bool) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace (fftArgs adx) s = parentTrace (fftArgs adx) t ∧ (parentTrace (fftArgs adx) s).length = 3 := by
  cases adx <;> simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [fftArgs_bytes,fftArgsOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,cmpCount,product_rdi_r15_144,product_rsi_r15_48]


theorem reversalArgs_grants (adx : Bool) : Grants a (reversalArgs adx) s := by
  cases adx <;>
  rw [reversalArgs_bytes] <;>
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩


theorem reversalArgs_public (adx : Bool) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace (reversalArgs adx) s = parentTrace (reversalArgs adx) t ∧ (parentTrace (reversalArgs adx) s).length = 3 := by
  cases adx <;> simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [reversalArgs_bytes,reversalArgsOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,cmpCount,product_rdi_r15_144,product_rsi_r15_48]


theorem compressArgs_grants : Grants a compressArgs s := by
  rw [compressArgs_bytes] <;>
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩


theorem compressArgs_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace compressArgs s = parentTrace compressArgs t ∧ (parentTrace compressArgs s).length = 4 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [compressArgs_bytes,compressArgsOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg,cmpCount,product_rdi_r15_144,product_rsi_r15_48]


end Crypto.Kzg.Fk20.X86_64
