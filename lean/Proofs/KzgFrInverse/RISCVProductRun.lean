import Proofs.KzgFrInverse.RISCVProducts

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr)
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

end Crypto.Kzg.FrInverse.RISCV64
