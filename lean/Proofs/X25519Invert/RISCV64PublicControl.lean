import Proofs.X25519Invert.RISCV64Public

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Access)

set_option maxRecDepth 8192 in
theorem table_observations (s : CPU) (i : Fin 255) (index : s.reg 18#5 = BitVec.ofNat 64 i.val) :
    observations tableCode s =
      [[.fetch s.pc 4], [.fetch (s.pc + 4#64) 2], [.fetch (s.pc + 6#64) 4],
       [.fetch (s.pc + 10#64) 4], [.fetch (s.pc + 14#64) 2],
       [.fetch (s.pc + 16#64) 4, .read (tableAddress s i.val) .double],
       [.fetch (s.pc + 20#64) 4], [.fetch (s.pc + 24#64) 4], [.fetch (s.pc + 28#64) 4]] := by
  simp (config := {decide := true}) [tableCode, tablePrefix, shiftLimb, maskLimb, skipProduct, observations,
    scalar, Op.step, Op.accesses, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put, index, scaled, BitVec.add_assoc, tableAddress]

theorem latch_observations (s : CPU) :
    observations latchCode s = [[.fetch s.pc 2], [.fetch (s.pc + 2#64) 4]] := by
  rfl

end Crypto.X25519.Invert.RISCV64
