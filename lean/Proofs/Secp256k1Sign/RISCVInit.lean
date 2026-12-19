import Proofs.Secp256k1Sign.SeedHeader
import Proofs.Secp256k1Sign.RISCVMacCopy
import Proofs.Secp256k1Sign.RISCVBlocks

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.HMACSHA256.ARM64 (writeWords)

def initHeader : List Op :=
  [scalar (.addi 5 0 56) 4,scalar (.store .double 5 2 0) 2,
   scalar (.addi 5 0 24) 2,scalar (.store .double 5 2 8) 2,
   scalar (.addi 5 0 32) 4,scalar (.store .double 5 2 16) 2,
   scalar (.store .double 0 2 24) 2,
   scalar (.store .double 0 2 32) 2,
   scalar (.store .double 0 2 40) 2,
   scalar (.store .double 0 2 48) 2,
   scalar (.addi 5 0 128) 4,scalar (.store .double 5 2 64) 2,
   scalar (.addi 5 0 24) 2,scalar (.store .double 5 2 72) 2,
   .core (.core (.core (.core (.lui 5 0x1010000)))),
   scalar (.addi 5 5 257) 4,scalar (.slli 5 5 16) 2,
   scalar (.addi 5 5 257) 4,scalar (.slli 5 5 16) 2,scalar (.addi 5 5 257) 4,
   scalar (.store .double 5 2 88) 2,
   scalar (.store .double 5 2 96) 2,
   scalar (.store .double 5 2 104) 2,
   scalar (.store .double 5 2 112) 2]

theorem init_header_bytes : span 374 24 = initHeader := by decide +kernel

structure HeaderInitialized (s t : CPU) : Prop where
  memory : t.mem = seedHeader s.mem (s.reg 2) false
  pc : t.pc = s.pc + 62#64
  stack : t.reg 2 = s.reg 2
  saved : ∀ r : Reg, r ≠ 5#5 → t.reg r = s.reg r

theorem init_header_effect (s : CPU) :
    HeaderInitialized s (runOps initHeader s) := by
  constructor
  all_goals try
    intro r ne
    have n5 : 5 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [initHeader,seedHeader,keyHeader,msgHeader,repeatWord,writeWords,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,CPU.write,Crypto.RISCV64.Width.store, *]

theorem init_header_public {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) : observations initHeader s = observations initHeader t := by
  change s.regs[2] = t.regs[2] at sp
  simp [initHeader,observations,scalar,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,CPU.put,pc,sp]

end Crypto.Secp256k1.Sign.RISCV64
