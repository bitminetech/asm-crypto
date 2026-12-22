import Proofs.Secp256k1Sign.RISCVLow
import Proofs.Secp256k1Sign.RISCVBlocks
import Proofs.P256ModPow.WordBits
import Proofs.ARM64.ImportedPaddingFinish

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModPow (limbAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

def storeWords (off : Addr) (width last : Nat) : List Op :=
  [scalar (.store .double 14 2 off) width,
   scalar (.store .double 15 2 (off + 8#64)) width,
   scalar (.store .double 16 2 (off + 16#64)) width,
   scalar (.store .double 17 2 (off + 24#64)) last]

theorem store_bytes :
    span 131 4 = storeWords 424 2 2 ∧
    span 257 4 = storeWords 456 2 2 ∧
    span 586 4 = storeWords 488 2 4 ∧
    span 639 4 = storeWords 776 4 4 ∧
    span 689 8 = fetchWords 808 4 ++ storeWords 744 4 4 := by
  decide +kernel

structure Staged (off : Addr) (width last : Nat) (s t : CPU) : Prop where
  memory : t.mem = writeWords (s.mem) (s.reg 2 + off) (limbAt (scalarWords s)) 4
  pc : t.pc = s.pc + BitVec.ofNat 64 (3 * width + last)
  saved : t.regs = s.regs

theorem store_effect (off : Addr) (width last : Nat) (s : CPU) :
    Staged off width last s (runOps (storeWords off width last) s) := by
  constructor <;> simp [storeWords,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,CPU.write,Crypto.RISCV64.Width.store,scalarWords,writeWords,limbAt,
    BitVec.ofNat_add,show 3 * width = width + (width + width) by omega]

theorem store_public (off : Addr) (width last : Nat) {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) :
    observations (storeWords off width last) s = observations (storeWords off width last) t := by
  change s.regs[2] = t.regs[2] at sp
  simp [storeWords,observations,scalar,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.write,CPU.reg,pc,sp]

end Crypto.Secp256k1.Sign.RISCV64
