import Proofs.Ed25519Sign.RISCV64Frame

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (CPU Access Instruction reg_put reg_advance reg_write memory_put memory_advance)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords)

private def copyWord (i : Nat) : List Op :=
  [scalar (.load .double 5 2 (BitVec.ofNat 64 (64 + 8 * i))) 2,
   scalar (.store .double 5 9 (BitVec.ofNat 64 (8 * i))) 4]

def copyR := copyWord 0 ++ copyWord 1 ++ copyWord 2 ++ copyWord 3 ++ [scalar (.addi 10 0 0#64) 2]

theorem copyR_decode : Segment.copySignature.code = copyR := by decide +kernel

set_option maxRecDepth 12000 in
theorem copiedR_effect (s : CPU) :
    let out := execute copyR s
    out.pc = s.pc + 26#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.reg 10#5 = 0#64 ∧ out.mem =
        (((s.mem.write64 (s.reg 9#5) (s.mem.read64 (s.reg 2#5 + 64#64))).write64
          (s.reg 9#5 + 8#64) ((s.mem.write64 (s.reg 9#5) (s.mem.read64 (s.reg 2#5 + 64#64))).read64 (s.reg 2#5 + 72#64))).write64
          (s.reg 9#5 + 16#64) ((execute (copyWord 0 ++ copyWord 1) s).mem.read64 (s.reg 2#5 + 80#64))).write64
          (s.reg 9#5 + 24#64) ((execute (copyWord 0 ++ copyWord 1 ++ copyWord 2) s).mem.read64 (s.reg 2#5 + 88#64)) := by
  simp (config := {decide := true}) [copyR, copyWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, reg_put, reg_advance, reg_write,
    memory_put, memory_advance, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem copy_data (s : CPU) : dataEvents copyR s =
    [.read (s.reg 2#5 + 64#64) .double, .write (s.reg 9#5) .double,
     .read (s.reg 2#5 + 72#64) .double, .write (s.reg 9#5 + 8#64) .double,
     .read (s.reg 2#5 + 80#64) .double, .write (s.reg 9#5 + 16#64) .double,
     .read (s.reg 2#5 + 88#64) .double, .write (s.reg 9#5 + 24#64) .double] := by
  simp (config := {decide := true}) [copyR, copyWord, dataEvents, scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Instruction.step, Crypto.RISCV64.Op.accesses,
    reg_put, reg_advance, reg_write, memory_put, memory_advance]

#print axioms copiedR_effect
#print axioms copy_data

end Crypto.Ed25519.Sign.RISCV64
