import Proofs.KzgFrInverse.RISCVEntry
import Proofs.KzgFrMul.RISCVEqual

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

inductive ProductSite where
  | square | multiply

def ProductSite.prepareOffset : ProductSite → Nat
  | .square => 0x80
  | .multiply => 0xa2

def ProductSite.rightOffset : ProductSite → Addr
  | .square => 0
  | .multiply => 32

def productBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvMultiplyDelta

def ProductSite.preparation (site : ProductSite) : List Op :=
  [scalar (.add 10#5 0#5 2#5) 2, scalar (.add 11#5 0#5 2#5) 2,
    match site with
    | .square => scalar (.add 12#5 0#5 2#5) 2
    | .multiply => scalar (.addi 12#5 2#5 32#64) 2]

def ProductSite.call (site : ProductSite) : Op :=
  .core (Crypto.AES128CTR.RISCV64.aesCall
    (BitVec.ofInt 64 (riscvMultiplyDelta - (site.prepareOffset + 6))))

set_option maxRecDepth 8192 in
theorem ProductSite.decoded (site : ProductSite) :
    [powerAt site.prepareOffset, powerAt (site.prepareOffset + 2), powerAt (site.prepareOffset + 4),
      powerAt (site.prepareOffset + 6)] = (site.preparation ++ [site.call]).map some := by
  cases site <;> decide +kernel

def ProductSite.entered (site : ProductSite) (s : CPU) := site.call.step (run site.preparation s)

theorem ProductSite.entry (site : ProductSite) (s : CPU) (base : Addr)
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset) :
    let called := site.entered s
    called.reg 10#5 = s.reg 2#5 ∧ called.reg 11#5 = s.reg 2#5 ∧
      called.reg 12#5 = s.reg 2#5 + site.rightOffset ∧ called.pc = productBase base ∧
      called.reg 1#5 = s.pc + 10#64 ∧ called.mem = s.mem ∧ called.reg 2#5 = s.reg 2#5 := by
  cases site <;>
    simp (config := {decide := true}) [ProductSite.entered, ProductSite.preparation, ProductSite.call,
      ProductSite.prepareOffset, ProductSite.rightOffset, productBase, run, scalar, Crypto.Poly1305.RISCV64.scalar,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.aesCall, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.reg, CPU.advance, CPU.put, pc, BitVec.add_assoc, riscvMultiplyDelta]

end Crypto.Kzg.FrInverse.RISCV64
