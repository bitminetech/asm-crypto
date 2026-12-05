import Proofs.KzgFrInverse.RISCVProductPath

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrMul.RISCV64 (Inputs Footprints SerialResult program saveRegs restore_saved)

theorem ProductSite.entered_public (site : ProductSite) (s : CPU) :
    (site.entered s).reg 9#5 = s.reg 9#5 ∧ (site.entered s).reg 18#5 = s.reg 18#5 ∧
      (site.entered s).reg 19#5 = s.reg 19#5 := by
  cases site <;>
    simp (config := {decide := true}) [ProductSite.entered, ProductSite.preparation, ProductSite.call,
      ProductSite.rightOffset, Crypto.Kzg.FrInverse.RISCV64.run, Crypto.X25519.Invert.RISCV64.scalar, Crypto.Poly1305.RISCV64.scalar,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.aesCall, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.reg, CPU.advance, CPU.put, BitVec.add_assoc]

structure ProductRegisters (site : ProductSite) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = powerBase base + BitVec.ofNat 64 site.returnOffset
  stack : t.reg 2#5 = s.reg 2#5
  destination : t.reg 9#5 = s.reg 9#5
  exponent : t.reg 18#5 = s.reg 18#5
  counter : t.reg 19#5 = s.reg 19#5

theorem ProductSite.retired_registers (site : ProductSite) {base : Addr} {s t : CPU} {answer : Words}
    (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (align : (powerBase base + BitVec.ofNat 64 site.returnOffset) &&& ~~~(1 : Addr) =
      powerBase base + BitVec.ofNat 64 site.returnOffset)
    (areas : Footprints (site.entered s)) (result : SerialResult (site.entered s) t answer) :
    ProductRegisters site base s t := by
  obtain ⟨_, _, _, _, link, _, stack⟩ := site.entry s (powerBase base) pc
  obtain ⟨dst, exp, count⟩ := site.entered_public s
  have address : (site.entered s).reg 1#5 = powerBase base + BitVec.ofNat 64 site.returnOffset := by
    rw [link, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have returned := result.pc
  change t.pc = (site.entered s).reg 1#5 &&& ~~~(1 : Addr) at returned
  rw [address, align] at returned
  exact ⟨returned, result.stack.trans stack,
    (restore_saved _ _ _ areas result (9#5, 1) (by decide +kernel)).trans dst,
    (restore_saved _ _ _ areas result (18#5, 2) (by decide +kernel)).trans exp,
    (restore_saved _ _ _ areas result (19#5, 3) (by decide +kernel)).trans count⟩

end Crypto.Kzg.FrInverse.RISCV64
