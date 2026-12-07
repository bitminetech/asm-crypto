import Proofs.BlsG2Compress.RISCVScanReplay
import Proofs.BlsFp2Sgn0.RISCVEntry

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute execute_append lift_execute)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution reservedStack savedBase)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

def captured (s : CPU) := execute capture s
def scanReady (s : CPU) := execute scanStart s
def scanned (s : CPU) := Crypto.Poly1305.RISCV64.execute (loopCode 12) s
def marked (s : CPU) := execute mark s

structure CaptureFacts (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 320#64
  input : t.reg 9#5 = s.reg 10#5
  output : t.reg 18#5 = s.reg 11#5
  pc : t.pc = s.pc + 32#64
  memory : t.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (savedBase s)
    (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem capture_effect (s : CPU) : CaptureFacts s (captured s) := by
  have effect := caller_enter_execution s 208
  let t := Crypto.Poly1305.RISCV64.execute (callerEnter 208) s
  have next : captured s = execute [move 9 10, move 18 11] t := by
    unfold captured capture
    rw [execute_append, lift_execute]
  have regs : t.regs = (s.put 2#5 (reservedStack s 208)).regs := effect.1
  have atPC : t.pc = s.pc + 28#64 := effect.2.1
  have stack : t.reg 2#5 = s.reg 2#5 - 320#64 := by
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
  have memory : t.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (savedBase s)
      (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13 := effect.2.2
  rw [next]
  constructor <;> simp (config := {decide := true}) [execute, move,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, Crypto.RISCV64.reg_advance,
    stack, input, output, atPC, memory, reg_zero, BitVec.add_assoc]
  exact reg_zero t

structure ScanStart (s t : CPU) : Prop where
  cursor : t.reg 29#5 = s.reg 9#5 + 192#64
  count : t.reg 7#5 = 12#64
  acc : t.reg 5#5 = 0#64
  sp : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  pc : t.pc = s.pc + 8#64
  memory : t.mem = s.mem

set_option maxRecDepth 15000 in
theorem scan_prepared (s : CPU) : ScanStart s (scanReady s) := by
  constructor <;> simp (config := {decide := true}) [scanReady, scanStart, insn, execute, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, Crypto.RISCV64.reg_advance, reg_zero, BitVec.add_assoc]

set_option maxRecDepth 16500 in
set_option maxHeartbeats 5600000 in
theorem scan_finished (s : CPU) : Crypto.BlsFp2SignBit.RISCV64.Reduction (scanReady s) (scanned (scanReady s)) 12 := by
  rw [scanned, same_loop]
  exact Crypto.BlsFp2SignBit.RISCV64.fold_effect (scanReady s) 12 (by decide) (scan_prepared s).count

structure MarkFacts (s t : CPU) : Prop where
  mask : t.reg 19#5 = if s.reg 5#5 = 0#64 then 192#64 else 128#64
  sp : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  pc : t.pc = s.pc + 10#64
  memory : t.mem = s.mem

set_option maxRecDepth 15000 in
theorem mark_effect (s : CPU) : MarkFacts s (marked s) := by
  constructor <;> simp (config := {decide := true}) [marked, mark, insn, execute, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, Crypto.RISCV64.reg_advance, reg_zero, BitVec.add_assoc]
  split <;> decide +kernel

end Crypto.BlsG2Compress.RISCV64
