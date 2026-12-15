import Proofs.Secp256k1ECDH.RISCVCalls
import Proofs.Secp256k1PointAdd.RISCVCopy

namespace Crypto.Secp256k1.ECDH.RISCV64


open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 17000
set_option maxHeartbeats 4000000

def storeScalar : List Op :=
  [scalar (.store .double 14 2 0) 2, scalar (.store .double 15 2 8) 2,
   scalar (.store .double 16 2 16) 2, scalar (.store .double 17 2 24) 2]

def setupMul := storeScalar
theorem setup_bytes : span 135 4 = setupMul := by decide +kernel

structure ScalarStored (s t : CPU) : Prop where
  pc : t.pc = s.pc + 8#64
  regs : t.regs = s.regs
  memory : t.mem = writeWords s.mem (s.reg 2#5) (fun i => s.reg (BitVec.ofNat 5 (14 + i))) 4

set_option linter.unusedSimpArgs false in
theorem scalar_stored (s : CPU) : ScalarStored s (execute storeScalar s) := by
  constructor <;> simp (config := {decide := true}) [storeScalar, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, CPU.advance, CPU.reg, CPU.write, writeWords, BitVec.add_assoc]

end Crypto.Secp256k1.ECDH.RISCV64
