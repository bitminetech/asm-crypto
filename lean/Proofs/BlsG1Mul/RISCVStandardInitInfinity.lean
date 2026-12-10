import Proofs.BlsG1Mul.RISCVStandardCopySetup
import Proofs.BlsG1Mul.RISCVStandardCopyPoint
import Proofs.BlsG1Mul.RISCVStandardInfinity

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG1Double (pointValue coordinates)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def initializedInfinity (s : CPU) : CPU := copyPrefix (execute initArgs s) 18

theorem initialize_infinity (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 50#64)
    (literal : InfinityModelLoaded s.mem (s.reg 21#5))
    (destinationValid : (⟨s.reg 2#5, 144⟩ : Region).Valid)
    (sourceValid : (⟨s.reg 21#5, 144⟩ : Region).Valid)
    (apart : (⟨s.reg 2#5, 144⟩ : Region).Disjoint ⟨s.reg 21#5, 144⟩)
    (rights : ∀ i < 18,
      (Access.read (s.reg 21#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 2#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    ∃ events, Replay (imagesAt entry) s events (initializedInfinity s) ∧
      pointValue (initializedInfinity s).mem (s.reg 2#5) = coordinates (G1.zero : G1 Fp) ∧
      (initializedInfinity s).pc = entry.pc + 74#64 ∧
      (initializedInfinity s).reg 2#5 = s.reg 2#5 ∧
      (initializedInfinity s).reg 9#5 = s.reg 9#5 ∧
      (initializedInfinity s).reg 18#5 = s.reg 18#5 ∧
      (initializedInfinity s).reg 19#5 = s.reg 19#5 ∧
      (initializedInfinity s).reg 20#5 = s.reg 20#5 ∧
      (initializedInfinity s).reg 21#5 = s.reg 21#5 := by
  let a := execute initArgs s
  have eff := init_args_effect s
  have setup := copy_setup_replay entry s true loaded executable pc
  have atCopy : a.pc = entry.pc + BitVec.ofNat 64 56 := by
    rw [eff.2.2.2.2.1, pc, BitVec.add_assoc]
    rfl
  have count : a.reg 7#5 = 18#64 := eff.2.2.1
  have da : a.reg 30#5 = s.reg 2#5 := eff.2.1
  have sa : a.reg 29#5 = s.reg 21#5 := eff.1
  have ma : a.mem = s.mem := eff.2.2.2.1
  have validD : (copyDest a).Valid := by simpa only [copyDest, da] using destinationValid
  have validS : (copySource a).Valid := by simpa only [copySource, sa] using sourceValid
  have separated : (copyDest a).Disjoint (copySource a) := by
    simpa only [copyDest, copySource, sa, da] using apart
  have permits : ∀ i < 18,
      (Access.read (a.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted a.mem = true ∧
      (Access.write (a.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted a.mem = true := by
    intro i hi
    simpa only [sa, da, ma] using rights i hi
  have copy := copy_prefix_replay entry a 56 (.inl rfl) (setup.keeps_code loaded)
    (setup.keeps_exec executable) atCopy count permits 18 (by decide)
  have value := copy_point a count validD validS separated
  have inf := infinity_point_of_model s.mem (s.reg 21#5) literal
  have regs := copy_prefix_registers a count 18 (by decide)
  have finalPC : (initializedInfinity s).pc = entry.pc + 74#64 := by
    change (copyPrefix a 18).pc = _
    rw [regs.pc, atCopy]
    simp only [show ¬18 < 18 by decide, if_neg]
    rw [BitVec.add_assoc]
    rfl
  have fr (r : Crypto.RISCV64.Reg) (h1 : r ≠ 28#5) (h2 : r ≠ 29#5)
      (h3 : r ≠ 30#5) (h4 : r ≠ 7#5) :
      (initializedInfinity s).reg r = a.reg r := regs.frame r h1 h2 h3 h4
  refine ⟨observations initArgs s ++ copyTrace a 18, setup.append copy, ?_, finalPC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change pointValue (copyPrefix a 18).mem (s.reg 2#5) = _
    rw [← da, value, ma, sa]
    exact inf
  · rw [fr 2#5 (by decide) (by decide) (by decide) (by decide)]; exact eff.2.2.2.2.2.1
  · rw [fr 9#5 (by decide) (by decide) (by decide) (by decide)]; exact eff.2.2.2.2.2.2.1
  · rw [fr 18#5 (by decide) (by decide) (by decide) (by decide)]; exact eff.2.2.2.2.2.2.2.1
  · rw [fr 19#5 (by decide) (by decide) (by decide) (by decide)]; exact eff.2.2.2.2.2.2.2.2.1
  · rw [fr 20#5 (by decide) (by decide) (by decide) (by decide)]; exact eff.2.2.2.2.2.2.2.2.2.1
  · rw [fr 21#5 (by decide) (by decide) (by decide) (by decide)]; exact eff.2.2.2.2.2.2.2.2.2.2

#print axioms initialize_infinity
end Crypto.BlsG1Mul.Standard.RISCV64
