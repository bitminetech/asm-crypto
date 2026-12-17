import Proofs.KzgG1Fft.X86Public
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
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64 (DataByte)
open Crypto.Baseline (Authority)

def MayRead (a : Authority) (v : Val) :=
  ∀ p, DataByte ⟨false,v,8⟩ p → canonical p = true ∧ a.readable p

def MayWrite (a : Authority) (v : Val) :=
  ∀ p, DataByte ⟨true,v,8⟩ p → canonical p = true ∧ a.writable p

variable {a : Authority}

theorem start_grants : DataGrants a start s := by
  rw [start_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem stageGuard_grants : DataGrants a stageGuard s := by
  rw [stageGuard_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem reset_grants : DataGrants a reset s := by
  rw [reset_bytes]
  refine ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem pairNext_grants : DataGrants a pairNext s := by
  rw [pairNext_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem stageNext_grants : DataGrants a stageNext s := by
  rw [stageNext_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem copyStart_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .rsp)) : DataGrants a copyStart s := by
  rw [copyStart_bytes]
  refine ⟨⟨[⟨false,s.regs.get .rsp,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first | exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_r9,imul_r11,imul_rdi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem indices_grants (live : s.ms = none)
    (g8 : MayWrite a (s.regs.get .rsp))
    (g11 : MayWrite a (s.regs.get .rsp + 8#64)) : DataGrants a indices s := by
  rw [indices_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp + 8#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first | exact g8 | exact g11
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_r9,imul_r11,imul_rdi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem copy_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .rsp + s.regs.get .rcx + 160#64))
    (g1 : MayWrite a (s.regs.get .rdx + s.regs.get .rcx)) : DataGrants a copy s := by
  rw [copy_bytes]
  refine ⟨⟨[⟨false,s.regs.get .rsp + s.regs.get .rcx + 160#64,8⟩],?_,?_⟩,⟨[⟨true,s.regs.get .rdx + s.regs.get .rcx,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first | exact g0 | exact g1
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_r9,imul_r11,imul_rdi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem productArgs_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .rsp + 8#64)) : DataGrants a productArgs s := by
  rw [productArgs_bytes]
  refine ⟨⟨[⟨false,s.regs.get .rsp + 8#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first | exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_r9,imul_r11,imul_rdi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem negArgs_grants : DataGrants a negArgs s := by
  rw [negArgs_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem diffArgs_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .rsp))
    (g2 : MayRead a (s.regs.get .rsp + 8#64)) : DataGrants a diffArgs s := by
  rw [diffArgs_bytes]
  refine ⟨⟨[⟨false,s.regs.get .rsp,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[⟨false,s.regs.get .rsp + 8#64,8⟩],?_,?_⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first | exact g0 | exact g2
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_r9,imul_r11,imul_rdi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem sumArgs_grants (live : s.ms = none)
    (g0 : MayRead a (s.regs.get .rsp)) : DataGrants a sumArgs s := by
  rw [sumArgs_bytes]
  refine ⟨⟨[⟨false,s.regs.get .rsp,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first | exact g0
    | simp (config := {decide := true}) (disch := first | exact live | rfl | decide)
        [imul_r9,imul_r11,imul_rdi,Scale.toVal,parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_add_operand,step_cmp_reg_reg]

theorem args_grants (adx : Bool) (c : Site)
    (live : s.ms = none)
    (lo : MayRead a (s.regs.get .rsp)) (hi : MayRead a (s.regs.get .rsp + 8#64)) :
    DataGrants a (arguments adx c) s := by
  cases c
  · exact trivial
  · exact productArgs_grants live hi
  · exact negArgs_grants
  · exact diffArgs_grants live lo hi
  · exact sumArgs_grants live lo

#print axioms copy_grants
#print axioms indices_grants
end Crypto.Kzg.G1Fft.X86_64
