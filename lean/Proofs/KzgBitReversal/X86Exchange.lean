import Proofs.KzgBitReversal.X86Address
import Proofs.KzgBitReversal.Memory
import Proofs.X86_64.Memory64

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

def exchangeWord (m : Mem) (a b : Val) : Mem :=
  (m.writeSize .q a (m.readSize .q b)).writeSize .q b (m.readSize .q a)

theorem exchange_byteview (m : Mem) (a b : Val) :
    byteView (exchangeWord m a b) = Crypto.KzgBitReversal.exchangeWord (byteView m) a b := by
  rw [exchangeWord, Crypto.KzgBitReversal.exchangeWord, byteView_write64, byteView_write64,
    byteView_read64, byteView_read64]

def transferCode : List Instr := exchange.take 4
def cursorCode : List Instr := (exchange.drop 4).take 3
def exchangeBranch : Instr := ⟨.jcc .ne (-26#64), 2⟩

theorem exchange_parts : exchange = transferCode ++ cursorCode ++ [exchangeBranch] := rfl

set_option maxRecDepth 8192 in
theorem transfer_effect (s : Cpu) (live : s.ms = none) :
    let out := execute transferCode s
    out.regs = (s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsi))).set .rdx
      (s.mem.readSize .q (s.regs.get .rdi)) ∧
    out.mem = exchangeWord s.mem (s.regs.get .rsi) (s.regs.get .rdi) ∧
    out.rip = s.rip + 12#64 ∧ out.ms = none := by
  simp (config := {decide := true}) [transferCode, exchange, execute, loadWord, saveWord, step_mov_reg_mem,
    step_mov_mem_reg, Operand.locked, Live, live, fromReg, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem,
    Cpu.getReg, Cpu.writeMem, Value.trunc_q, Value.writeView_q, Regs.get_set_ne, BitVec.add_assoc, exchangeWord]

private theorem add_eight (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (immediate .add r 8) s = {s with
      regs := s.regs.set r (s.regs.get r + 8#64),
      flags := Flags.add .q (s.regs.get r) 8#64 s.flags,
      rip := s.rip + 4#64} := by
  simp [immediate, step, Cpu.stopped, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags,
    Cpu.setReg, Cpu.setRip, Flags.addResult, Value.trunc_q, Value.writeView_q, wellFormed2,
    Operand.isMem, live]

set_option maxRecDepth 8192 in
theorem cursor_effect (s : Cpu) (live : s.ms = none) :
    let out := execute cursorCode s
    out.regs = ((s.regs.set .rsi (s.regs.get .rsi + 8#64)).set .rdi
      (s.regs.get .rdi + 8#64)).set .rcx (s.regs.get .rcx - 8#64) ∧
    out.flags = Flags.sub .q (s.regs.get .rcx) 8#64
      (Flags.add .q (s.regs.get .rdi) 8#64 (Flags.add .q (s.regs.get .rsi) 8#64 s.flags)) ∧
    out.mem = s.mem ∧ out.rip = s.rip + 12#64 ∧ out.ms = none := by
  let left := step (immediate .add .rsi 8) s
  let right := step (immediate .add .rdi 8) left
  have leftEq := add_eight s .rsi live
  have leftLive : left.ms = none := by rw [show left = _ from leftEq]; exact live
  have rightEq := add_eight left .rdi leftLive
  have rightLive : right.ms = none := by rw [show right = _ from rightEq]; exact leftLive
  change (step (immediate .sub .rcx 8) right).regs = _ ∧ (step (immediate .sub .rcx 8) right).flags = _ ∧
    (step (immediate .sub .rcx 8) right).mem = _ ∧ (step (immediate .sub .rcx 8) right).rip = _ ∧
    (step (immediate .sub .rcx 8) right).ms = _
  unfold immediate
  rw [step_sub_reg_imm _ _ _ rightLive, show right = _ from rightEq, show left = _ from leftEq]
  simp (config := {decide := true}) [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.subResult,
    Regs.get_set_ne, BitVec.add_assoc, live]

structure ExchangeOutcome (s out : Cpu) : Prop where
  registers : out.regs = (s.regs |>.set .rax (s.mem.readSize .q (s.regs.get .rsi))
    |>.set .rdx (s.mem.readSize .q (s.regs.get .rdi)) |>.set .rsi (s.regs.get .rsi + 8#64)
    |>.set .rdi (s.regs.get .rdi + 8#64) |>.set .rcx (s.regs.get .rcx - 8#64))
  memory : out.mem = exchangeWord s.mem (s.regs.get .rsi) (s.regs.get .rdi)
  pc : out.rip = s.rip + if s.regs.get .rcx = 8#64 then 26#64 else 0#64
  live : out.ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem exchange_effect (s : Cpu) (live : s.ms = none) (target : canonical s.rip = true) :
    ExchangeOutcome s (execute exchange s) := by
  let data := execute transferCode s
  let cursors := execute cursorCode data
  obtain ⟨dataRegs, dataMem, dataPC, dataLive⟩ := transfer_effect s live
  obtain ⟨regs, flags, mem, pc, ready⟩ := cursor_effect data dataLive
  have fallthrough : cursors.rip + 2#64 = s.rip + 26#64 := by
    rw [pc, dataPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have again : cursors.rip + 2#64 + (-26#64) = s.rip := by
    rw [fallthrough, BitVec.add_assoc]
    have sum : 26#64 + (-26#64) = 0#64 := by decide +kernel
    rw [sum, BitVec.add_zero]
  have zeroFlag : Cc.ne.eval cursors.flags = !(decide (s.regs.get .rcx = 8#64)) := by
    rw [flags, dataRegs]
    have last : (s.regs.get .rcx - 8#64 = 0#64) ↔ (s.regs.get .rcx = 8#64) := by
      rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
    by_cases done : s.regs.get .rcx = 8#64 <;>
      simp (config := {decide := true}) [Cc.eval, Regs.get_set_ne, Flags.sub, Flags.fromResult,
        Flags.subResult, Value.isZero, Value.trunc_q, last, done]
  rw [exchange_parts, execute_append, execute_append]
  change ExchangeOutcome s (step exchangeBranch cursors)
  rw [exchangeBranch, step_jcc _ _ ready (fun _ => by rwa [again]), zeroFlag, again, fallthrough]
  change data.regs = _ at dataRegs
  change data.mem = _ at dataMem
  by_cases done : s.regs.get .rcx = 8#64 <;>
    constructor <;> simp (config := {decide := true}) [done, Cpu.setRip, regs, dataRegs, mem,
      dataMem, ready, Regs.get_set_ne]

end Crypto.KzgBitReversal.X86_64
