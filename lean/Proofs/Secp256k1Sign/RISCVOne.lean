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

def storeOne : List Op :=
  [scalar (.addi 5 0 1) 2,scalar (.store .double 5 2 936) 4,
   scalar (.store .double 0 2 944) 4,scalar (.store .double 0 2 952) 4,scalar (.store .double 0 2 960) 4]

theorem one_bytes : span 333 5 = storeOne := by decide +kernel

structure OneReady (s t : CPU) : Prop where
  memory : t.mem = putOne s.mem (s.reg 2)
  pc : t.pc = s.pc + 18#64
  stack : t.reg 2 = s.reg 2
  saved : ∀ r : Reg, r ≠ 5#5 → t.reg r = s.reg r

theorem one_effect (s : CPU) :
    OneReady s (runOps storeOne s) := by
  constructor
  all_goals try
    intro r ne
    have n5 : 5 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [storeOne,putOne,oneWord,writeWords,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,CPU.write,Crypto.RISCV64.Width.store, *]

theorem one_public {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) : observations storeOne s = observations storeOne t := by
  change s.regs[2] = t.regs[2] at sp
  simp [storeOne,observations,scalar,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,CPU.put,pc,sp]

end Crypto.Secp256k1.Sign.RISCV64
