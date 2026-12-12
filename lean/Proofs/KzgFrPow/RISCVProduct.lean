import Proofs.KzgFrPow.RISCVLinkedCode
import Proofs.KzgFrMul.RISCVEqual

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

inductive ProductSite where
  | square | multiply

def ProductSite.prepareOffset : ProductSite → Nat
  | .square => 0x80
  | .multiply => 0xa2

def ProductSite.leftOffset : ProductSite → Addr
  | .square => 0
  | .multiply => 64

def ProductSite.rightOffset : ProductSite → Addr
  | .square => 0
  | .multiply => 32

def ProductSite.outputOffset : ProductSite → Addr
  | .square => 64
  | .multiply => 0

def productBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvMultiplyDelta

def ProductSite.preparation : ProductSite → List Op
  | .square => [scalar (.add 10 0 2) 2, scalar (.add 11 0 2) 2, scalar (.addi 12 2 64) 2]
  | .multiply => [scalar (.addi 10 2 64) 2, scalar (.addi 11 2 32) 2, scalar (.add 12 0 2) 2]

def run : List Op → CPU → CPU
  | [], s => s
  | op :: rest, s => run rest (op.step s)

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
    called.reg 10#5 = s.reg 2#5 + site.leftOffset ∧ called.reg 11#5 = s.reg 2#5 + site.rightOffset ∧
      called.reg 12#5 = s.reg 2#5 + site.outputOffset ∧ called.pc = productBase base ∧
      called.reg 1#5 = s.pc + 10#64 ∧ called.mem = s.mem ∧ called.reg 2#5 = s.reg 2#5 := by
  cases site <;>
    simp (config := {decide := true}) [ProductSite.entered, ProductSite.preparation, ProductSite.call,
      ProductSite.prepareOffset, ProductSite.leftOffset, ProductSite.rightOffset, ProductSite.outputOffset, productBase, run, scalar, Crypto.Poly1305.RISCV64.scalar,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.aesCall, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.reg, CPU.advance, CPU.put, pc, BitVec.add_assoc, riscvMultiplyDelta]

open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Kzg.FrMul.RISCV64 (Inputs SerialResult serial_effect)

def ProductSite.result (site : ProductSite) (s : CPU) : CPU :=
  execute Crypto.Kzg.FrMul.RISCV64.program (site.entered s)

def ProductSite.returnOffset (site : ProductSite) : Nat := site.prepareOffset + 10

theorem ProductSite.run (site : ProductSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (linkAligned : (base + BitVec.ofNat 64 site.returnOffset) &&& ~~~(1 : Addr) =
      base + BitVec.ofNat 64 site.returnOffset)
    (inputs : Inputs (site.entered s)) :
    ∃ answer, SerialResult (site.entered s) (site.result s) answer ∧
      (site.result s).pc = base + BitVec.ofNat 64 site.returnOffset ∧
      (site.result s).reg 2#5 = s.reg 2#5 ∧
      (site.result s).reg 1#5 = base + BitVec.ofNat 64 site.returnOffset := by
  obtain ⟨_, _, _, _, link, _, stack⟩ := site.entry s base pc
  have ret : (site.entered s).reg 1#5 = base + BitVec.ofNat 64 site.returnOffset := by
    rw [link, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  obtain ⟨answer, proof⟩ := serial_effect (site.entered s) inputs
  have returnPC := proof.pc
  change (site.result s).pc = (site.entered s).reg 1#5 &&& ~~~(1 : Addr) at returnPC
  rw [ret, linkAligned] at returnPC
  exact ⟨answer, proof, returnPC, proof.stack.trans stack, proof.link.trans ret⟩

end Crypto.Kzg.FrPow.RISCV64
