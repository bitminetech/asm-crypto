import Proofs.Secp256k1Verify.RISCVMatchCode

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign (bit64)
open Sign.RISCV64 (scalarWords)

structure Decided (s t : CPU) (b : Bool) : Prop where
  flag : t.reg 21 = bit64 b
  pc : t.pc = s.pc + 46#64
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  output : t.reg 20 = s.reg 20



set_option maxHeartbeats 9000000 in
theorem compare_effect (s : CPU)  :
    Decided s (runOps compareR s)
      ((scalarWords s).value == (readLimbs s.mem (s.reg 2 + 544#64)).value) := by
  rw [← difference_zero]
  constructor <;> simp (config := {decide := true})
    [compareR,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,scalarWords,readLimbs,difference,bit64,
      BitVec.add_assoc,Crypto.RISCV64.Width.load]

end Crypto.Secp256k1.Verify.RISCV64
