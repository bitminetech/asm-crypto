import Proofs.KzgFk20.X86PadWord
import Proofs.KzgFk20.X86Products
import Proofs.KzgFk20.Headers
import Proofs.KzgBlobToKzgCommitment.X86Arguments

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect store_immediate_effect storeImmediate execute_append)
open Crypto.Kzg.Challenge.X86_64 (lea_q)


open Crypto.Kzg.Fk20.Image

theorem firstAxis_effect (s : Cpu) (live : s.ms = none) :
    let u := execute firstAxis s
    u.regs.get .rcx = s.rip + 5560#64 ∧
    u.regs.get .rsi = (s.regs.get .r12 + s.regs.get .r15 * 144#64 + 524288#64) ∧
    u.regs.get .rdx = (s.regs.get .r12 + s.regs.get .r15 * 144#64 + 524288#64) + 0#64 ∧
    u.rip = s.rip + 25#64 ∧
    u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  simp (config := {decide := true}) (disch := first | exact live | rfl | decide) [firstAxis,padOps,
    countDelta,strideDelta,orderDelta,x86OrderDelta,x86CountDelta,x86StrideDelta,x86ADXOrderDelta,x86ADXCountDelta,x86ADXStrideDelta,
    execute,product_rsi_r15_144,product_rdi_r15_144,product_rsi_r15_48,step_lea,step_add_reg_reg,step_mov_reg_imm,step_mov_reg_reg,
    Ea.offset,Scale.toVal,Ea.addr,Regs.get_set_same,Regs.get_set_ne,fromReg,Flags.addResult,
    Value.trunc_q,Value.writeView,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    live,BitVec.add_assoc]
  all_goals try rw [BitVec.add_comm _ (s.regs.get .r14)]
  all_goals rfl


theorem secondAxis_effect (s : Cpu) (live : s.ms = none) :
    let u := execute secondAxis s
    u.regs.get .rcx = s.rip + 5489#64 ∧
    u.regs.get .rsi = s.regs.get .rsi ∧
    u.regs.get .rdx = s.regs.get .rsi + 48#64 ∧
    u.rip = s.rip + 11#64 ∧
    u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  simp (config := {decide := true}) (disch := first | exact live | rfl | decide) [secondAxis,padOps,
    countDelta,strideDelta,orderDelta,x86OrderDelta,x86CountDelta,x86StrideDelta,x86ADXOrderDelta,x86ADXCountDelta,x86ADXStrideDelta,
    execute,product_rsi_r15_144,product_rdi_r15_144,product_rsi_r15_48,step_lea,step_add_reg_reg,step_mov_reg_imm,step_mov_reg_reg,
    Ea.offset,Scale.toVal,Ea.addr,Regs.get_set_same,Regs.get_set_ne,fromReg,Flags.addResult,
    Value.trunc_q,Value.writeView,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    live,BitVec.add_assoc]
  all_goals try rw [BitVec.add_comm _ (s.regs.get .r14)]
  all_goals rfl

theorem lastAxis_effect (s : Cpu) (live : s.ms = none) :
    let u := execute lastAxis s
    u.regs.get .rcx = s.regs.get .rsi + 96#64 ∧
    u.regs.get .rsi = s.regs.get .rsi ∧
    u.regs.get .rax = 0#64 ∧
    u.rip = s.rip + 6#64 ∧
    u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  simp (config := {decide := true}) (disch := first | exact live | rfl | decide) [lastAxis,padOps,
    countDelta,strideDelta,orderDelta,x86OrderDelta,x86CountDelta,x86StrideDelta,x86ADXOrderDelta,x86ADXCountDelta,x86ADXStrideDelta,
    execute,product_rsi_r15_144,product_rdi_r15_144,product_rsi_r15_48,step_lea,step_add_reg_reg,step_mov_reg_imm,step_mov_reg_reg,
    Ea.offset,Scale.toVal,Ea.addr,Regs.get_set_same,Regs.get_set_ne,fromReg,Flags.addResult,
    Value.trunc_q,Value.writeView,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    live,BitVec.add_assoc,step_xor_reg_reg,Value.trunc,Size.mask]
  all_goals try rw [BitVec.add_comm _ (s.regs.get .r14)]
  all_goals rfl


end Crypto.Kzg.Fk20.X86_64
