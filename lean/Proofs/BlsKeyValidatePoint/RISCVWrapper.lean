import Proofs.BlsKeyValidatePoint.RISCVStack
import Proofs.BlsG1Uncompress.RISCVReturn
import Proofs.BlsG1InSubgroup.RISCVWrapperCalls

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.BlsKeyValidatePoint.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution reservedStack savedBase scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute execute_append lift_execute)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.AES128CTR.RISCV64 (decodeChunk run_keeps_register)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_stack caller_return_memory)
open Crypto.BlsG1Uncompress.RISCV64 (insn)

def code : List Op := riscvInstructions.filterMap decodeChunk

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

def capture : List Op := (callerEnter 160).map Op.core ++ [move 9 10, move 18 11, move 11 2]

theorem capture_code : code.take 17 = capture := by decide +kernel

structure Captured (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 272#64
  input : t.reg 9#5 = s.reg 10#5
  output : t.reg 18#5 = s.reg 11#5
  parserInput : t.reg 10#5 = s.reg 10#5
  scratch : t.reg 11#5 = t.reg 2#5
  pc : t.pc = s.pc + 34#64
  memory : t.mem = writeWords s.mem (savedBase s)
    (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : CPU) : Captured s (execute capture s) := by
  obtain ⟨regs, pc, mem⟩ := caller_enter_execution s 160
  let t := Crypto.Poly1305.RISCV64.execute (callerEnter 160) s
  have prepare : execute capture s = execute [move 9 10, move 18 11, move 11 2] t := by
    rw [capture, execute_append, lift_execute]
  have stack : t.reg 2#5 = s.reg 2#5 - 272#64 := by
    change (if 2#5 = 0#5 then 0#64 else t.regs[2]) = _
    rw [regs]
    simp [CPU.put, reservedStack]
  have input : t.reg 10#5 = s.reg 10#5 := by
    change (if 10#5 = 0#5 then 0#64 else t.regs[10]) = _
    rw [regs]
    simp [CPU.put, CPU.reg]
  have output : t.reg 11#5 = s.reg 11#5 := by
    change (if 11#5 = 0#5 then 0#64 else t.regs[11]) = _
    rw [regs]
    simp [CPU.put, CPU.reg]
  change t.pc = _ at pc
  change t.mem = _ at mem
  rw [prepare]
  constructor <;> simp (config := {decide := true}) [execute, move,
    Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, pc_put, pc_advance, reg_advance, stack, input, output, pc, mem, BitVec.add_assoc]
  exact reg_zero t

def statusOp (ok : Bool) : Op := insn (.addi 10 0 (if ok then 0 else 5)) 2

theorem status_effect (ok : Bool) (s : CPU) :
    (statusOp ok).step s = (s.advance 2).put 10#5 (if ok then 0#64 else 5#64) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  cases ok <;> simp [statusOp, insn, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]

def finish (ok : Bool) : List Op := statusOp ok :: (callerLeave 160).map Op.core

def returned (ok : Bool) (s : CPU) : CPU := execute (finish ok) s

theorem finish_code (ok : Bool) : (code.drop (if ok then 42 else 58)).take 16 = finish ok := by
  cases ok <;> decide +kernel

private theorem returned_exec (ok : Bool) (s : CPU) :
    returned ok s = Crypto.Poly1305.RISCV64.execute (callerLeave 160) ((statusOp ok).step s) := by
  unfold returned finish
  change execute ([statusOp ok] ++ (callerLeave 160).map Op.core) s = _
  rw [execute_append, lift_execute]
  rfl

theorem returned_address (ok : Bool) (s : CPU) :
    (returned ok s).pc = s.mem.read64 (s.reg 2#5 + 160#64) &&& ~~~(1#64) := by
  let t := (s.advance 2).put 10#5 (if ok then 0#64 else 5#64)
  have sp : t.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have mem : t.mem = s.mem := rfl
  rw [returned_exec, Crypto.Poly1305.RISCV64.caller_return_pc, status_effect]
  change t.mem.read64 (t.reg 2#5 + 160#64) &&& ~~~(1#64) = _
  rw [sp, mem]

theorem returned_saved (ok : Bool) (s : CPU) (slot : Crypto.HMACSHA256.RISCV64.FrameSlot)
    (present : slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots) :
    (returned ok s).reg slot.register =
      s.mem.read64 (Crypto.Poly1305.RISCV64.frameSlotAddress 160 s slot) := by
  let t := (s.advance 2).put 10#5 (if ok then 0#64 else 5#64)
  have sp : t.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have mem : t.mem = s.mem := rfl
  rw [returned_exec, Crypto.Poly1305.RISCV64.caller_return_slot _ _ _ present, status_effect]
  change t.mem.read64 (Crypto.Poly1305.RISCV64.frameSlotAddress 160 t slot) = _
  rw [mem, Crypto.Poly1305.RISCV64.frameSlotAddress, sp]
  rfl

theorem returned_effect (ok : Bool) (s : CPU) :
    (returned ok s).reg 10#5 = (if ok then 0#64 else 5#64) ∧
    (returned ok s).reg 2#5 = s.reg 2#5 + 272#64 ∧
    (returned ok s).mem = s.mem := by
  let mid := (statusOp ok).step s
  have exec : returned ok s = Crypto.Poly1305.RISCV64.execute (callerLeave 160) mid := by
    unfold returned finish
    change execute ([statusOp ok] ++ (callerLeave 160).map Op.core) s = _
    rw [execute_append, lift_execute]
    rfl
  have saved : ∀ op ∈ (callerLeave 160).map Op.core, op.registerTarget ≠ some 10#5 := by decide +kernel
  have midStack : mid.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [mid, status_effect, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have midMemory : mid.mem = s.mem := by simp [mid, status_effect, CPU.put, CPU.advance]
  refine ⟨?_, ?_, ?_⟩
  · rw [exec, ← lift_execute]
    change (Crypto.AES128CTR.RISCV64.runDecoded ((callerLeave 160).map Op.core) mid).reg 10#5 = _
    rw [run_keeps_register _ _ _ saved]
    simp (config := {decide := true}) [mid, status_effect, Crypto.RISCV64.reg_put]
  · rw [exec, caller_return_stack, midStack]
  · rw [exec, caller_return_memory, midMemory]


def parserCall : Op := BlsG1InSubgroup.RISCV64.linkedCall (-10896) 34
def subgroupCall : Op := BlsG1InSubgroup.RISCV64.linkedCall (-11392) 72
def parserGuard : Op := insn (.branch .ne 10 0 100) 2
def subgroupArgs : List Op := [move 10 2, insn (.addi 11 2 144) 2]
def subgroupFlag : Op := insn (.load .double 5 2 144) 2
def subgroupGuard : Op := insn (.branch .eq 5 0 60) 4

theorem route_code :
    (code.drop 17).take 2 = [parserCall, parserGuard] ∧
      (code.drop 28).take 5 = subgroupArgs ++ [subgroupCall, subgroupFlag, subgroupGuard] := by
  decide +kernel

end Crypto.BlsKeyValidatePoint.RISCV64
