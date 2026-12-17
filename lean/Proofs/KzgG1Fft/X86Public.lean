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

def times_r9 (s : Cpu) := step ⟨.imulr .q .r9 (.reg .rcx) none,4⟩ s

theorem imul_r9 (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .r9 (.reg .rcx) none,4⟩ s =
      {s with regs := s.regs.set .r9 (s.regs.get .r9 * s.regs.get .rcx), rip := s.rip + 4#64, flags := (times_r9 s).flags, oracle := (times_r9 s).oracle} := product_r9 s live

def times_r11 (s : Cpu) := step ⟨.imulr .q .r11 (.reg .rcx) none,4⟩ s

theorem imul_r11 (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .r11 (.reg .rcx) none,4⟩ s =
      {s with regs := s.regs.set .r11 (s.regs.get .r11 * s.regs.get .rcx), rip := s.rip + 4#64, flags := (times_r11 s).flags, oracle := (times_r11 s).oracle} := product_r11 s live

def times_rdi (s : Cpu) := step ⟨.imulr .q .rdi (.reg .r10) none,4⟩ s

theorem imul_rdi (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .rdi (.reg .r10) none,4⟩ s =
      {s with regs := s.regs.set .rdi (s.regs.get .rdi * s.regs.get .r10), rip := s.rip + 4#64, flags := (times_rdi s).flags, oracle := (times_rdi s).oracle} := product_rdi s live

theorem start_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace start s = parentTrace start t ∧ (parentTrace start s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [start_bytes,startOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem stageGuard_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace stageGuard s = parentTrace stageGuard t ∧ (parentTrace stageGuard s).length = 2 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [stageGuard_bytes,stageGuardOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem reset_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace reset s = parentTrace reset t ∧ (parentTrace reset s).length = 1 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [reset_bytes,resetOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem pairNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace pairNext s = parentTrace pairNext t ∧ (parentTrace pairNext s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [pairNext_bytes,pairNextOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem stageNext_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace stageNext s = parentTrace stageNext t ∧ (parentTrace stageNext s).length = 3 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [stageNext_bytes,stageNextOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem copyStart_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace copyStart s = parentTrace copyStart t ∧ (parentTrace copyStart s).length = 2 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [copyStart_bytes,copyStartOps,pc,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem indices_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace indices s = parentTrace indices t ∧ (parentTrace indices s).length = 17 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [indices_bytes,indicesOps,pc,imul_r9,imul_r11,imul_rdi,
    sp,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

end Crypto.Kzg.G1Fft.X86_64
