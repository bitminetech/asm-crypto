import Proofs.BlsG1InSubgroup.RISCVFrontValues
import Proofs.BlsG1InSubgroup.RISCVScalarLiteral

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsG1Mul.Standard.RISCV64 (entryStack AmbientResult)
open Crypto.BlsG1Double (pointRegion pointValue onCurve)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open EthLib.Cryptography.Bls (blsX Fp G1)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem scalar_frame_outside_stack {base : Addr} {original s child out : CPU} {again : Bool}
    (stack : s.reg 2#5 = original.reg 2#5 - 448#64) (valid : (fullStack original).Valid)
    (entry : ScalarEntry again base s child)
    (frame : ∀ a, (scopeAt base original).protected a → ¬(entryStack child).Contains a →
      ¬(pointRegion (child.reg 12#5)).Contains a → out.mem.cells a = s.mem.cells a) :
    ∀ a, (scopeAt base original).protected a → ¬(fullStack original).Contains a →
      out.mem.cells a = s.mem.cells a := by
  intro a held outside
  apply frame a held
  · intro inside
    rw [scalar_stack (entry.stack.trans stack)] at inside
    exact outside (slice_inside _ _ _ valid (by simp [fullStack]) (by decide) a inside)
  · intro inside
    rw [scalar_output stack entry] at inside
    have fits : scalarOutputOffset again + 144 ≤ (fullStack original).bytes := by
      change scalarOutputOffset again + 144 ≤ 2496
      cases again <;> decide
    exact outside (slice_inside _ _ _ valid fits (by decide) a inside)

theorem scalar_compare_values {base : Addr} {first middle final : CPU} {p q : G1 Fp}
    (start : first.pc = base + BitVec.ofNat 64 (scalarSetupOffset false))
    (firstResult : AmbientResult (runDecoded (scalarEntry false) first) middle p)
    (secondResult : AmbientResult (runDecoded (scalarEntry true) middle) final (Crypto.BlsG1Mul.reference blsX p))
    (value : pointValue final.mem ((runDecoded (scalarEntry true) middle).reg 12#5) =
      Crypto.BlsG1Double.coordinates q)
    (input : pointValue final.mem (final.reg 9#5) = Crypto.BlsG1Double.coordinates p)
    (beta : FieldValue final (betaAddr base) G1.beta) :
    ArithmeticValues base final (coordinates p.x p.y p.z) G1.beta (pointScratch q.x q.y q.z) := by
  have next := (scalar_phase_returns start firstResult).1
  have finalSP := (scalar_phase_returns next secondResult).2.1
  have entry := scalar_entry true base middle next
  have outAddr : (runDecoded (scalarEntry true) middle).reg 12#5 = final.reg 2#5 :=
    entry.output.trans finalSP.symm
  rw [outAddr] at value
  refine ⟨fun j => point_values input j, beta, ?_⟩
  intro j x selected
  fin_cases j
  · have take : q.x = x := Option.some.inj selected
    rw [← take]
    exact point_values value 0
  · have take : q.y = x := Option.some.inj selected
    rw [← take]
    exact point_values value 1
  · have take : q.z = x := Option.some.inj selected
    rw [← take]
    exact point_values value 2
  all_goals contradiction

#print axioms scalar_frame_outside_stack
#print axioms scalar_compare_values

end Crypto.BlsG1InSubgroup.RISCV64
