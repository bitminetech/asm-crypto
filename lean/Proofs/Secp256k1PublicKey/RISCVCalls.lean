import Proofs.Secp256k1PublicKey.RISCVEntry

namespace Crypto.Secp256k1.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (aesCall)
open PublicKeyImage.RISCV64 (mulSite mulTarget affineSite affineTarget)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

def mulArguments : List Op :=
  [scalar (.addi 12 2 128) 2, scalar (.add 11 0 2) 2, scalar (.addi 10 2 32) 2]

def affineArguments : List Op :=
  [scalar (.addi 10 2 128) 2, scalar (.addi 11 2 224) 2]

def callMul : Op := .core (aesCall (BitVec.ofNat 64 (mulTarget - mulSite)))
def callAffine : Op := .core (aesCall (BitVec.ofNat 64 (affineTarget - affineSite)))

theorem child_call_images :
    span 162 4 = mulArguments ++ [callMul] ∧
    span 166 3 = affineArguments ++ [callAffine] := by decide +kernel

structure MulEntry (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = mulBase base
  link : t.reg 1#5 = base + 534#64
  output : t.reg 12#5 = s.reg 2#5 + 128#64
  scalar : t.reg 11#5 = s.reg 2#5
  generator : t.reg 10#5 = s.reg 2#5 + 32#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem enter_mul {base : Addr} {s : CPU} (pc : s.pc = base + 524#64) :
    MulEntry base s (execute (mulArguments ++ [callMul]) s) := by
  constructor <;> simp (config := {decide := true}) [mulArguments, callMul, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.aesCall,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.reg, CPU.advance,
    mulBase, mulTarget, mulSite, pc, BitVec.add_assoc]

structure AffineEntry (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = affineBase base
  link : t.reg 1#5 = base + 542#64
  output : t.reg 11#5 = s.reg 2#5 + 224#64
  point : t.reg 10#5 = s.reg 2#5 + 128#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem enter_affine {base : Addr} {s : CPU} (pc : s.pc = base + 534#64) :
    AffineEntry base s (execute (affineArguments ++ [callAffine]) s) := by
  constructor <;> simp (config := {decide := true}) [affineArguments, callAffine, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.aesCall, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.put, CPU.reg, CPU.advance,
    affineBase, affineTarget, affineSite, pc, BitVec.add_assoc]

end Crypto.Secp256k1.PublicKey.RISCV64
