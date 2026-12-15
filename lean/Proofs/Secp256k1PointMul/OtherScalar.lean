import Proofs.Secp256k1PointMul.Scalar
import Proofs.Secp256k1PointMul.Code
import Proofs.ModularAdd.RISCVEffects
import Proofs.P256ModMul.X86Serial

namespace Crypto.Secp256k1.PointMul

open Crypto.P256.ModPow (limbAt)

namespace X86_64

open X86
open Crypto.P256.ModMul.X86_64 (readLimbs)

def scalarLimb (s : Cpu) (i : Fin 256) : Val :=
  s.regs.get .rbp + BitVec.ofNat 64 (8 * (i.val / 64))

theorem scalar_input_bit (s : Cpu) (i : Fin 256) :
    (s.mem.readSize .q (scalarLimb s i)).getLsbD (i.val % 64) =
      (readLimbs s.mem (s.regs.get .rbp)).value.testBit i.val := by
  have limb : s.mem.readSize .q (scalarLimb s i) =
      limbAt (readLimbs s.mem (s.regs.get .rbp)) (i.val / 64) := by
    have bound : i.val / 64 ≤ 3 := by have := i.isLt; omega
    interval_cases k : i.val / 64 <;> simp [scalarLimb, readLimbs, limbAt, k]
  rw [limb]
  exact scalar_limb_bit _ i

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def scalarLimb (s : CPU) (i : Fin 256) : Addr :=
  s.reg 18 + BitVec.ofNat 64 (8 * (i.val / 64))

theorem scalar_input_bit (s : CPU) (i : Fin 256) :
    (s.mem.read64 (scalarLimb s i)).getLsbD (i.val % 64) =
      (readLimbs s.mem (s.reg 18)).value.testBit i.val := by
  have limb : s.mem.read64 (scalarLimb s i) =
      limbAt (readLimbs s.mem (s.reg 18)) (i.val / 64) := by
    have bound : i.val / 64 ≤ 3 := by have := i.isLt; omega
    interval_cases k : i.val / 64 <;> simp [scalarLimb, readLimbs, limbAt, k]
  rw [limb]
  exact scalar_limb_bit _ i

end RISCV64

end Crypto.Secp256k1.PointMul
