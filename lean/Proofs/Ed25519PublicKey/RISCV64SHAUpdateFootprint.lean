import Proofs.SHA512Block.RISCV64SeedUpdateCallSail
import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedUpdateInitial_dataEvents (s : CPU) :
    dataEvents seedUpdateInitial s =
      [.read (s.reg 11#5 + 8#64) .double, .read (s.reg 11#5 + 16#64) .double,
       .read (s.reg 10#5 + 64#64) .double, .write (s.reg 10#5 + 64#64) .double] := by
  simp (config := {decide := true}) [seedUpdateInitial, dataEvents, Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    CPU.advance, CPU.put, CPU.reg]

end Crypto.Ed25519.PublicKey.RISCV64
