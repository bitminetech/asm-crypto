import Proofs.Secp256k1Sign.RISCVOne
import Proofs.Secp256k1Sign.RISCVSeedWrite
import Proofs.Secp256k1Sign.Literal
import Proofs.Secp256k1Sign.RISCVMacCopy
import Proofs.Secp256k1Sign.RISCVBlocks

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.HMACSHA256.ARM64 (writeWords)

def seedPad : List Op :=
  [scalar (.addi 6 0 0) 2]

theorem pad_bytes : span 325 1 = seedPad := by decide +kernel

structure SeedPadded (s t : CPU) : Prop where
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 2#64
  stack : t.reg 2 = s.reg 2
  cursor : t.reg 6 = 0
  saved : ∀ r : Reg, r ≠ 6#5 → t.reg r = s.reg r

theorem pad_effect (s : CPU) :
    SeedPadded s (runOps seedPad s) := by
  constructor
  all_goals try
    intro r ne
    have n6 : 6 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [seedPad,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.reg,CPU.put, *]

theorem pad_public {s t : CPU} (pc : s.pc = t.pc) :
    observations seedPad s = observations seedPad t := by
  simp [seedPad,observations,pc,scalar,Op.accesses,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses]

end Crypto.Secp256k1.Sign.RISCV64
