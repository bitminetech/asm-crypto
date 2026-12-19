import Proofs.Secp256k1Verify.RISCVFrameTrace

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)

structure Written (s t : CPU) : Prop where
  pc : t.pc = s.pc + 6#64
  stack : t.reg 2 = s.reg 2
  status : t.reg 10 = 0
  memory : t.mem = s.mem.write64 (s.reg 20) (s.reg 21)

theorem publish_effect {s : CPU} :
    Written s (runOps publish s) := by
  constructor <;> simp (config := {decide := true}) [publish,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,CPU.write,Crypto.RISCV64.Width.store]

theorem publish_public {s t : CPU} (pc : s.pc = t.pc)
    (out : s.reg 20 = t.reg 20) :
    observations publish s = observations publish t := by
  change s.regs[20] = t.regs[20] at out
  simp (config := {decide := true}) [publish,observations,Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.advance,CPU.reg,CPU.write,Crypto.RISCV64.Width.store,pc,out]

end Crypto.Secp256k1.Verify.RISCV64
