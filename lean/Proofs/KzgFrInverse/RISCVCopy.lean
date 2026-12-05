import Proofs.KzgFrInverse.RISCVEntry
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)

def copyCounter : Op := scalar (.addi 7#5 0#5 4#64) 2

def copyLoop : List Op :=
  [scalar (.load .double 28#5 29#5 0#64) 4,
    scalar (.store .double 28#5 30#5 0#64) 4,
    scalar (.addi 29#5 29#5 8#64) 2,
    scalar (.addi 30#5 30#5 8#64) 2,
    scalar (.addi 7#5 7#5 (-1#64)) 2,
    scalar (.branch .ne 7#5 0#5 (-14#64)) 4]

private def boundary (offset index : Nat) : Option Op :=
  powerAt (offset + ([0, 4, 8, 10, 12, 14][index]!))

set_option maxRecDepth 8192 in
theorem copy_sites :
    [0x28, 0x4a, 0xb8].all (fun off => (List.range 6).all (fun idx =>
      boundary off idx == copyLoop[idx]?) && powerAt (off - 2) == some copyCounter) = true := by
  decide +kernel

def copiedStep (s : CPU) : CPU :=
  let value := s.mem.read64 (s.reg 29#5)
  let mem := s.mem.write64 (s.reg 30#5) value
  let next := (((s.put 28#5 value).put 29#5 (s.reg 29#5 + 8#64)).put 30#5 (s.reg 30#5 + 8#64)).put
    7#5 (s.reg 7#5 - 1#64)
  {next with
    mem := mem,
    pc := if s.reg 7#5 = 1#64 then s.pc + 18#64 else s.pc}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem copy_effect (s : CPU) : run copyLoop s = copiedStep s := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  have same (a : Addr) : a + 0#64 = a := BitVec.add_zero a
  have condition (word : Addr) : word + (-1#64) = 0#64 ↔ word = 1#64 := by
    constructor
    · intro eq
      have bump := congrArg (· + 1#64) eq
      simpa only [BitVec.add_assoc, show (-1#64) + 1#64 = 0#64 by decide +kernel, BitVec.add_zero,
        BitVec.zero_add] using bump
    · rintro rfl
      decide +kernel
  simp (config := {decide := true}) [copyLoop, copiedStep, run, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    CPU.reg, CPU.advance, CPU.put, CPU.write, zero, same, BitVec.sub_eq_add_neg, BitVec.add_assoc, condition]
  by_cases done : s.reg 7#5 = 1#64 <;> simp_all [CPU.reg, Crypto.RISCV64.Branch.taken, condition, BitVec.add_assoc]

end Crypto.Kzg.FrInverse.RISCV64
