import Proofs.KzgFft.HalfWord
import Proofs.KzgFft.RISCVCopy
import Proofs.KzgFft.RISCVIndices

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false

open Crypto.P256.ModAdd.ARM64 (WriteBlock writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

def Written (s t : CPU) (k : Nat) : Prop :=
  t.pc = s.pc + 22#64 ∧
  t.mem = writeLimbs (s.mem) (s.reg 2#5) (halfWords k) ∧
  t.reg 2#5 = s.reg 2#5 ∧
  t.reg 8#5 = s.reg 8#5 ∧
  t.reg 9#5 = s.reg 9#5 ∧
  t.reg 18#5 = s.reg 18#5 ∧
  t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧
  t.reg 21#5 = s.reg 21#5 ∧
  t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧
  t.reg 24#5 = s.reg 24#5 ∧
  t.reg 25#5 = s.reg 25#5 ∧
  t.reg 26#5 = s.reg 26#5 ∧
  t.reg 27#5 = s.reg 27#5

theorem half_effect (s : CPU) (k : Nat) (bound : k < 59) (depth : s.reg 21#5 = BitVec.ofNat 64 k)
     : Written s (runCode halfWrite s) k := by
  simp (config := {decide := true}) [Written,halfWrite_bytes,halfWriteOps,runCode,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,
    Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,Crypto.RISCV64.pc_advance,
    Crypto.RISCV64.memory_advance,Crypto.RISCV64.Width.store,Crypto.RISCV64.memory_write,
    Crypto.RISCV64.reg_write,Crypto.RISCV64.pc_write,BitVec.add_assoc,depth,
    writeLimbs,wordAt,writeWords,halfWords,high_limb_rv bound]

  rw [show s.reg 0#5 = 0#64 by rfl,BitVec.toNat_ofNat,show 0 % 2^64 + 63 = 63 by decide]
  congr 1
  simpa using high_limb bound

#print axioms half_effect
end Crypto.Kzg.Fft.RISCV64
