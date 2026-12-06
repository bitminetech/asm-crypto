import Proofs.KzgShiftVals.RISCVReturnAddress

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrMul.RISCV64 (program SerialResult Footprints resultRegion leftRegion rightRegion stackRegion)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def Site.destination (site : Site) (s : CPU) : Addr :=
  match site with
  | .value => (s.reg 20#5 <<< 5) + s.reg 9#5
  | .power => s.reg 2#5

def Site.operand (site : Site) (s : CPU) : Addr :=
  match site with
  | .value => s.reg 2#5
  | .power => s.reg 19#5

private theorem Site.setup (site : Site) (s : CPU) :
    ∃ width, Setup s (execute site.operands s) (site.destination s) (site.destination s) (site.operand s) width := by
  cases site
  · exact ⟨10, value_arguments s⟩
  · exact ⟨6, power_arguments s⟩

theorem Site.arguments (site : Site) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.start) :
    let t := site.called s
    t.reg 10#5 = site.destination s ∧ t.reg 11#5 = site.destination s ∧ t.reg 12#5 = site.operand s ∧
    t.mem = s.mem ∧ ∀ r ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg), t.reg r = s.reg r := by
  obtain ⟨width, prep⟩ := site.setup s
  dsimp only
  have effect := (site.prepare s).trans (site.call_effect (site.prepare_pc pc))
  have keep (r : Reg) (different : r ≠ 1#5) :
      (site.called s).reg r = (execute site.operands s).reg r := by
    rw [effect, registers_at_pc, reg_put, if_neg different]
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).symm
    · simp [zero]
  refine ⟨(keep 10 (by decide)).trans prep.destination, (keep 11 (by decide)).trans prep.left,
    (keep 12 (by decide)).trans prep.right, (congrArg CPU.mem effect).trans prep.memory, ?_⟩
  intro r member
  exact (keep r (by intro eq; subst r; exact (by decide : (1#5 : Reg) ∉ [2#5, 9#5, 18#5, 19#5, 20#5]) member)).trans
    (prep.saved r member)

theorem value_pointer {base : Addr} {c : Invocation base} {s : CPU} {i : Nat}
    (index : s.reg 20#5 = BitVec.ofNat 64 i) (values : s.reg 9#5 = c.cpu.reg 10#5) :
    Site.value.destination s = (scalarArea c i).base := by
  change (s.reg 20#5 <<< 5) + s.reg 9#5 = c.cpu.reg 10#5 + BitVec.ofNat 64 (32 * i)
  rw [index, values, BitVec.add_comm]
  apply congrArg (c.cpu.reg 10#5 + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change ((i % 2 ^ 64) * 32) % 2 ^ 64 = (32 * i) % 2 ^ 64
  rw [Nat.mul_comm 32 i, Nat.mul_mod i 32, Nat.mul_mod (i % 2 ^ 64) 32, Nat.mod_mod]

end Crypto.Kzg.ShiftVals.RISCV64
