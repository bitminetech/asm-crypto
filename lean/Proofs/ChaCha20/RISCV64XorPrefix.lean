import Proofs.ChaCha20.RISCV64XorPath

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Reg Width)
open Crypto.HMACSHA256.RISCV64 (setPC)
open Crypto.Baseline

def xorPrefix : List Op :=
  [xorScalar (.load .word 12#5 12#5 0#64) 2, xorScalar (.load .double 5#5 14#5 0#64),
   xorMove 14#5 15#5, xorMove 15#5 5#5]

theorem xor_prefix_decoded : linkedFragment xorOffset xorPrefix = true := by decide +kernel

def xorCounterAddress (s : CPU) : Addr := s.reg 12#5
def xorCountAddress (s : CPU) : Addr := s.reg 14#5

def xorBufferState (s : CPU) : CPU :=
  let count := s.mem.read64 (xorCountAddress s)
  let counter := (s.mem.read32 (xorCounterAddress s)).signExtend 64
  setPC ((((s.put 12#5 counter).put 5#5 count).put 14#5 (s.reg 15#5)).put 15#5 count) (s.pc + 10#64)

theorem xorBufferState_reg (s : CPU) (r : Reg)
    (tmp : r ≠ 5#5) (counter : r ≠ 12#5) (target : r ≠ 14#5) (count : r ≠ 15#5) :
    (xorBufferState s).reg r = s.reg r := by
  have different (i : Reg) (h : r ≠ i) : i.toNat ≠ r.toNat :=
    fun same => h (BitVec.eq_of_toNat_eq same.symm)
  have t5 : 5 ≠ r.toNat := different 5#5 tmp
  have t12 : 12 ≠ r.toNat := different 12#5 counter
  have t14 : 14 ≠ r.toNat := different 14#5 target
  have t15 : 15 ≠ r.toNat := different 15#5 count
  simp [xorBufferState, setPC, CPU.reg, CPU.put, t5, t12, t14, t15]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem xor_prefix_effect (s : CPU) : execute xorPrefix s = xorBufferState s := by
  simp (config := {decide := true}) [xorPrefix, xorBufferState, xorCounterAddress, xorCountAddress,
    execute, xorScalar, xorMove, Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, CPU.advance, CPU.reg, CPU.put, Vector.getElem_set, setPC, BitVec.add_assoc]

end Crypto.ChaCha20.RISCV64
