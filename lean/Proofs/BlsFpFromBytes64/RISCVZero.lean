import Proofs.BlsFpFromBytes64.RISCVFrame

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open Crypto.X25519.Add.RISCV64 (scalar)

@[local simp] private theorem rebuilt_reg (s : CPU) (p : Addr) (m : Arm64.Memory) (r : BitVec 5) :
    (CPU.mk p s.regs m).reg r = s.reg r := rfl

@[local simp] private theorem zero_register (s : CPU) : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s

def zeroSeeded (s : CPU) : CPU :=
  {((s.put 30 (s.reg 2 + 64#64)).put 7 4#64) with pc := s.pc + 6#64}

def zeroStep (s : CPU) : CPU :=
  let next := s.reg 7 - 1#64
  {((s.put 30 (s.reg 30 + 8#64)).put 7 next) with
    pc := if next = 0#64 then s.pc + 12#64 else s.pc
    mem := s.mem.write64 (s.reg 30) 0#64}

theorem zero_setup_effect (s : CPU) : execute zeroSetup s = zeroSeeded s := by
  simp [zeroSetup, zeroSeeded, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, BitVec.add_assoc]

private def zeroPrefix : List Op :=
  [scalar (.store .double 0 30 0) 4, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2]

private def zeroBranch : Op := scalar (.branch .ne 7 0 (-8#64)) 4

private def beforeBranch (s : CPU) : CPU :=
  { ((s.put 30 (s.reg 30 + 8#64)).put 7 (s.reg 7 - 1#64)) with
    pc := s.pc + 8#64
    mem := s.mem.write64 (s.reg 30) 0#64 }

private theorem prefix_effect (s : CPU) : execute zeroPrefix s = beforeBranch s := by
  simp [zeroPrefix, beforeBranch, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.write,
    Crypto.RISCV64.Width.store, Crypto.RISCV64.reg_put, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    BitVec.reduceAdd]
  rfl

theorem zero_body_effect (s : CPU) : execute zeroBody s = zeroStep s := by
  have shape : zeroBody = zeroPrefix ++ [zeroBranch] := rfl
  rw [shape, execute_append, prefix_effect]
  change zeroBranch.step (beforeBranch s) = _
  have count : (beforeBranch s).reg 7#5 = s.reg 7 - 1#64 := by
    change ((s.put 30 (s.reg 30 + 8#64)).put 7 (s.reg 7 - 1#64)).reg 7#5 = _
    rw [Crypto.RISCV64.reg_put]
    rfl
  simp [zeroBranch, zeroStep, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
    count, CPU.advance]
  split <;> simp_all [beforeBranch, BitVec.add_assoc, BitVec.reduceAdd]

def zeroPath : List Op := zeroSetup ++ zeroBody ++ zeroBody ++ zeroBody ++ zeroBody

def zeroedMemory (s : CPU) : Arm64.Memory :=
  (((s.mem.write64 (s.reg 2 + 64#64) 0#64).write64 (s.reg 2 + 72#64) 0#64).write64
    (s.reg 2 + 80#64) 0#64).write64 (s.reg 2 + 88#64) 0#64

structure Cleared (s t : CPU) : Prop where
  memory : t.mem = zeroedMemory s
  stack : t.reg 2 = s.reg 2
  destination : t.reg 9 = s.reg 9
  source : t.reg 18 = s.reg 18
  count : t.reg 7 = 0#64
  pc : t.pc = s.pc + 18#64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem zero_path_effect (s : CPU) : Cleared s (execute zeroPath s) := by
  simp only [zeroPath, execute_append, zero_setup_effect, zero_body_effect]
  constructor <;>
    simp (config := {decide := true}) [zeroSeeded, zeroStep, zeroedMemory, Crypto.RISCV64.reg_put,
      BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.BlsFpFromBytes64.RISCV64
