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

theorem shiftStart_effect (s : Cpu) (live : s.ms = none) :
    let u := execute shiftStart s
    u.rip = s.rip + 6#64 ∧
    u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = 1#64 := by
  simp (config := {decide := true}) (disch := first | exact live | rfl | decide) [shiftStart_bytes,shiftStartOps,
    countDelta,strideDelta,orderDelta,x86OrderDelta,x86CountDelta,x86StrideDelta,x86ADXOrderDelta,x86ADXCountDelta,x86ADXStrideDelta,
    execute,product_rdi_r15_144,product_rsi_r15_48,step_lea,step_add_reg_reg,step_mov_reg_imm,step_mov_reg_reg,
    Ea.offset,Scale.toVal,Ea.addr,Regs.get_set_same,Regs.get_set_ne,fromReg,Flags.addResult,
    Value.trunc_q,Value.writeView,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    live,BitVec.add_assoc]
  all_goals try rw [BitVec.add_comm _ (s.regs.get .r14)]
  all_goals rfl

theorem padStart_effect (s : Cpu) (live : s.ms = none) :
    let u := execute padStart s
    u.rip = s.rip + 6#64 ∧
    u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = 63#64 := by
  simp (config := {decide := true}) (disch := first | exact live | rfl | decide) [padStart_bytes,padStartOps,
    countDelta,strideDelta,orderDelta,x86OrderDelta,x86CountDelta,x86StrideDelta,x86ADXOrderDelta,x86ADXCountDelta,x86ADXStrideDelta,
    execute,product_rdi_r15_144,product_rsi_r15_48,step_lea,step_add_reg_reg,step_mov_reg_imm,step_mov_reg_reg,
    Ea.offset,Scale.toVal,Ea.addr,Regs.get_set_same,Regs.get_set_ne,fromReg,Flags.addResult,
    Value.trunc_q,Value.writeView,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    live,BitVec.add_assoc]
  all_goals try rw [BitVec.add_comm _ (s.regs.get .r14)]
  all_goals rfl

theorem proofStart_effect (s : Cpu) (live : s.ms = none) :
    let u := execute proofStart s
    u.rip = s.rip + 3#64 ∧
    u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = 0#64 := by
  simp (config := {decide := true}) (disch := first | exact live | rfl | decide) [proofStart_bytes,proofStartOps,
    countDelta,strideDelta,orderDelta,x86OrderDelta,x86CountDelta,x86StrideDelta,x86ADXOrderDelta,x86ADXCountDelta,x86ADXStrideDelta,
    execute,product_rdi_r15_144,product_rsi_r15_48,step_lea,step_add_reg_reg,step_mov_reg_imm,step_mov_reg_reg,
    Ea.offset,Scale.toVal,Ea.addr,Regs.get_set_same,Regs.get_set_ne,fromReg,Flags.addResult,
    Value.trunc_q,Value.writeView,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    live,BitVec.add_assoc,step_xor_reg_reg,Value.trunc,Size.mask]
  all_goals try rw [BitVec.add_comm _ (s.regs.get .r14)]
  all_goals rfl

theorem rootsArgs_effect (adx : Bool) (s : Cpu) (live : s.ms = none) :
    let u := execute (rootsArgs adx) s
    u.regs.get .rdi = s.rip + BitVec.ofInt 64 (orderDelta adx - 369) ∧
    u.regs.get .rsi = s.regs.get .r12 + 542720#64 ∧
    u.rip = s.rip + 18#64 ∧
    u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  cases adx <;>
  simp (config := {decide := true}) (disch := first | exact live | rfl | decide) [rootsArgs_bytes,rootsArgsOps,
    countDelta,strideDelta,orderDelta,x86OrderDelta,x86CountDelta,x86StrideDelta,x86ADXOrderDelta,x86ADXCountDelta,x86ADXStrideDelta,
    execute,product_rdi_r15_144,product_rsi_r15_48,step_lea,step_add_reg_reg,step_mov_reg_imm,step_mov_reg_reg,
    Ea.offset,Scale.toVal,Ea.addr,Regs.get_set_same,Regs.get_set_ne,fromReg,Flags.addResult,
    Value.trunc_q,Value.writeView,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    live,BitVec.add_assoc]
  all_goals try rw [BitVec.add_comm _ (s.regs.get .r14)]
  all_goals rfl

theorem fftArgs_effect (adx : Bool) (s : Cpu) (live : s.ms = none) :
    let u := execute (fftArgs adx) s
    u.regs.get .rdi = s.regs.get .r12 + 524288#64 ∧
    u.regs.get .rsi = s.rip + BitVec.ofInt 64 (countDelta adx - 392) ∧
    u.regs.get .rdx = s.regs.get .r12 + 542720#64 ∧
    u.rip = s.rip + 23#64 ∧
    u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  cases adx <;>
  simp (config := {decide := true}) (disch := first | exact live | rfl | decide) [fftArgs_bytes,fftArgsOps,
    countDelta,strideDelta,orderDelta,x86OrderDelta,x86CountDelta,x86StrideDelta,x86ADXOrderDelta,x86ADXCountDelta,x86ADXStrideDelta,
    execute,product_rdi_r15_144,product_rsi_r15_48,step_lea,step_add_reg_reg,step_mov_reg_imm,step_mov_reg_reg,
    Ea.offset,Scale.toVal,Ea.addr,Regs.get_set_same,Regs.get_set_ne,fromReg,Flags.addResult,
    Value.trunc_q,Value.writeView,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    live,BitVec.add_assoc]
  all_goals try rw [BitVec.add_comm _ (s.regs.get .r14)]
  all_goals rfl

theorem reversalArgs_effect (adx : Bool) (s : Cpu) (live : s.ms = none) :
    let u := execute (reversalArgs adx) s
    u.regs.get .rdi = s.regs.get .r12 + 524288#64 ∧
    u.regs.get .rsi = s.rip + BitVec.ofInt 64 (countDelta adx - 420) ∧
    u.regs.get .rdx = s.rip + BitVec.ofInt 64 (strideDelta adx - 420) ∧
    u.rip = s.rip + 22#64 ∧
    u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  cases adx <;>
  simp (config := {decide := true}) (disch := first | exact live | rfl | decide) [reversalArgs_bytes,reversalArgsOps,
    countDelta,strideDelta,orderDelta,x86OrderDelta,x86CountDelta,x86StrideDelta,x86ADXOrderDelta,x86ADXCountDelta,x86ADXStrideDelta,
    execute,product_rdi_r15_144,product_rsi_r15_48,step_lea,step_add_reg_reg,step_mov_reg_imm,step_mov_reg_reg,
    Ea.offset,Scale.toVal,Ea.addr,Regs.get_set_same,Regs.get_set_ne,fromReg,Flags.addResult,
    Value.trunc_q,Value.writeView,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    live,BitVec.add_assoc]
  all_goals try rw [BitVec.add_comm _ (s.regs.get .r14)]
  all_goals rfl

theorem compressArgs_effect (s : Cpu) (live : s.ms = none) :
    let u := execute compressArgs s
    u.regs.get .rdi = s.regs.get .r12 + s.regs.get .r15 * 144#64 + 524288#64 ∧
    u.regs.get .rsi = s.regs.get .r14 + s.regs.get .r15 * 48#64 ∧
    u.rip = s.rip + 22#64 ∧
    u.mem = s.mem ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  simp (config := {decide := true}) (disch := first | exact live | rfl | decide) [compressArgs_bytes,compressArgsOps,
    countDelta,strideDelta,orderDelta,x86OrderDelta,x86CountDelta,x86StrideDelta,x86ADXOrderDelta,x86ADXCountDelta,x86ADXStrideDelta,
    execute,product_rdi_r15_144,product_rsi_r15_48,step_lea,step_add_reg_reg,step_mov_reg_imm,step_mov_reg_reg,
    Ea.offset,Scale.toVal,Ea.addr,Regs.get_set_same,Regs.get_set_ne,fromReg,Flags.addResult,
    Value.trunc_q,Value.writeView,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    live,BitVec.add_assoc]
  all_goals try rw [BitVec.add_comm _ (s.regs.get .r14)]
  all_goals rfl

end Crypto.Kzg.Fk20.X86_64
