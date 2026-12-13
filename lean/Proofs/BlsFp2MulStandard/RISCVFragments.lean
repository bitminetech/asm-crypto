import Proofs.BlsFp2MulStandard.RISCVLinked
import Proofs.BlsFp2MulStandard.RISCVEntry
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.BlsFp2MulStandard.Image (riscvInstructions)
open Crypto.RISCV64 (CPU Addr Reg reg_zero reg_put)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def savedRegister : Nat → Reg
  | 0 => 1 | 1 => 9 | 2 => 18 | _ => 19

def savedBase (s : CPU) : Addr := s.reg 2 - 32#64

def spillMemory (s : CPU) : Arm64.Memory :=
  writeWords s.mem (savedBase s) (fun i => s.reg (savedRegister i)) 4

structure Captured (s t : CPU) : Prop where
  result : t.reg 9 = s.reg 12
  left : t.reg 18 = s.reg 10
  right : t.reg 19 = s.reg 11
  stack : t.reg 2 = s.reg 2 - 224#64
  pc : t.pc = s.pc + 16#64
  memory : t.mem = spillMemory s

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem captured (s : CPU) : Captured s (runDecoded capture s) := by
  constructor <;> simp (config := {decide := true}) [capture, move, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc, BitVec.sub_eq_add_neg, spillMemory,
    Arm64.Memory.writeSized, Arm64.Memory.write64, Crypto.RISCV64.Width.store,
    writeWords, savedRegister, savedBase]

def prepareOffset : Site → Nat
  | .leftSum => 16 | .rightSum => 28 | .cross => 40 | .low => 50
  | .high => 60 | .crossMinusLow => 74 | .imaginary => 84 | .real => 96

set_option maxRecDepth 16000 in
theorem call_fragments (site : Site) :
    checkFragment riscvInstructions (prepareOffset site) (arguments site) = true ∧
    checkFragment riscvInstructions site.rvOffset [call site] = true := by
  cases site <;> decide +kernel

end Crypto.BlsFp2MulStandard.RISCV64
