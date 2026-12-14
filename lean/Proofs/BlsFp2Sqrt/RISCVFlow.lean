import Proofs.BlsFp2Sqrt.RISCVPowerPair
import Proofs.BlsFp2Sqrt.RISCVInversePair
import Proofs.BlsFp2Sqrt.Montgomery

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Region)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpSqrt (from_toFp fromFp_canonical)
open EthLib.Cryptography.Bls (Fp)
open Crypto.AES128CTR.RISCV64 (observations_length)

def workspace (initial current : CPU) (j : Fin 4) :=
  (readLimbs current.mem (slot initial j).base).value

def inputFp (initial : CPU) (j : Fin 2) :=
  toFp (readLimbs initial.mem (coefficient initial j).base).value

theorem canonical_coefficient {base : Addr} (c : Invocation base) (j : Fin 2) :
    (readLimbs c.cpu.mem (coefficient c.cpu j).base).value < modulus := by
  fin_cases j
  · change (readLimbs c.cpu.mem ((inputArea c.cpu).base + 0#64)).value < modulus
    rw [BitVec.add_zero]
    exact c.canonicalInput.1
  · exact c.canonicalInput.2

theorem coefficient_kept {base : Addr} {c : Invocation base} {s : CPU}
    (read : ∀ p, (coefficient c.cpu 0).Contains p ∨ (coefficient c.cpu 1).Contains p →
      s.mem.cells p = c.cpu.mem.cells p) (j : Fin 2) :
    (readLimbs s.mem (coefficient c.cpu j).base).value = fromFp (inputFp c.cpu j) := by
  have same : ReadSame s.mem c.cpu.mem (coefficient c.cpu j) := by
    intro p held
    apply read
    fin_cases j
    · exact .inl held
    · exact .inr held
  rw [same.limbs (coefficient_window c j).extent (by change 48 ≤ 48; decide)]
  exact (from_toFp _ (canonical_coefficient c j)).symm

theorem keep_workspace {base : Addr} {c : Invocation base} {s out : CPU}
    (j : Fin 4) (stable : ∀ p, (slot c.cpu j).Contains p → out.mem.cells p = s.mem.cells p) :
    workspace c.cpu out j = workspace c.cpu s j := by
  exact congrArg Crypto.BlsFpNeg.Words.value
    (ReadSame.limbs stable (slot_window c j).extent (by change 48 ≤ 48; decide))

theorem scalar_saved {base : Addr} {c : Invocation base} {i : Site} {s entry out : CPU} {v : Nat}
    (reg : Entered c i s entry) (result : ScalarResult c i entry out v) (j : Fin 4)
    (other : destination i ≠ j) : workspace c.cpu out j = workspace c.cpu s j := by
  apply keep_workspace
  intro p held
  exact (result.frame p (fun h => child_disjoint_slot c j p ⟨h, held⟩)
    (fun h => distinct_slots c other p ⟨h, held⟩)).trans (congrArg (fun m : Arm64.Memory => m.cells p) reg.memory)

theorem scalar_input {base : Addr} {c : Invocation base} {i : Site} {s entry out : CPU} {v : Nat}
    (reg : Entered c i s entry) (result : ScalarResult c i entry out v) (j : Fin 2)
    (p : Addr) (held : (coefficient c.cpu j).Contains p) : out.mem.cells p = s.mem.cells p := by
  have input := coefficient_inside c j held
  exact (result.frame p (fun h => c.stackInput p ⟨child_inside c p h, input⟩)
    (fun h => c.stackInput p ⟨slot_inside c _ h, input⟩)).trans (congrArg (fun m : Arm64.Memory => m.cells p) reg.memory)

end Crypto.BlsFp2Sqrt.RISCV64
