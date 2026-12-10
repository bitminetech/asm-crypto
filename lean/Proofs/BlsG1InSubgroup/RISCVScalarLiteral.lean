import Proofs.BlsG1InSubgroup.RISCVScalarResources
import Proofs.BlsG1InSubgroup.FixedRoundBridge

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.BlsG1Mul.Standard.RISCV64 (entryStack AmbientResult)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsG1Double (pointValue coordinates onCurve)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice_inside)
open EthLib.Cryptography.Bls (blsX Fp G1)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

attribute [local irreducible] Arm64.Memory.read64

def ScalarLiteralLoaded (base : Addr) (s : CPU) : Prop :=
  readLimbs s.mem (scalarLiteral base).base = ⟨0xD201000000010000#64,0,0,0⟩

theorem scalar_literal_value {base : Addr} {s child : CPU} {again : Bool}
    (entry : ScalarEntry again base s child) (loaded : ScalarLiteralLoaded base s) :
    (readLimbs child.mem (child.reg 11#5)).value = blsX := by
  have pointer : child.reg 11#5 = (scalarLiteral base).base := entry.scalar
  rw [pointer,entry.memory,show readLimbs s.mem (scalarLiteral base).base = _ from loaded]
  decide +kernel

theorem scalar_literal_preserved {base : Addr} {original s child out : CPU} {again : Bool}
    (loaded : ScalarLiteralLoaded base s) (validCode : (scalarLiteral base).Valid)
    (stack : s.reg 2#5 = original.reg 2#5 - 448#64) (validStack : (fullStack original).Valid)
    (apart : (fullStack original).Disjoint (scalarLiteral base)) (entry : ScalarEntry again base s child)
    (frame : ∀ a, (scopeAt base original).protected a → ¬(entryStack child).Contains a →
      ¬(pointRegion (child.reg 12#5)).Contains a → out.mem.cells a = s.mem.cells a) :
    ScalarLiteralLoaded base out := by
  have childStack := scalar_stack (entry.stack.trans stack)
  have childOutput := scalar_output stack entry
  have cell (a : Addr) (contains : (scalarLiteral base).Contains a) : out.mem.cells a = s.mem.cells a := by
    apply frame a (.inl (.inr (.inl contains)))
    · intro inside
      rw [childStack] at inside
      exact apart a ⟨slice_inside _ _ _ validStack (by simp [fullStack]) (by decide) a inside,contains⟩
    · intro inside
      rw [childOutput] at inside
      have fits : scalarOutputOffset again + 144 ≤ (fullStack original).bytes := by change scalarOutputOffset again + 144 ≤ 2496; cases again <;> decide
      exact apart a ⟨slice_inside _ _ _ validStack fits (by decide) a inside,contains⟩
  have limb (i : Nat) (inside : i + 8 ≤ 32) :
      out.mem.read64 ((scalarLiteral base).base + BitVec.ofNat 64 i) =
        s.mem.read64 ((scalarLiteral base).base + BitVec.ofNat 64 i) := by
    apply read64_eq_of_cells
    intro j
    apply cell
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ validCode _ (by
      change i + j.val < 32
      have := j.isLt
      omega)
  have w0 : out.mem.read64 (scalarLiteral base).base = s.mem.read64 (scalarLiteral base).base :=
    by simpa only [BitVec.add_zero] using limb 0 (by decide)
  have w1 := limb 8 (by decide)
  have w2 := limb 16 (by decide)
  have w3 := limb 24 (by decide)
  have wordMatch : readLimbs out.mem (scalarLiteral base).base = readLimbs s.mem (scalarLiteral base).base := by
    unfold readLimbs
    rw [w0, show out.mem.read64 ((scalarLiteral base).base + 8#64) = s.mem.read64 ((scalarLiteral base).base + 8#64) from w1,
      show out.mem.read64 ((scalarLiteral base).base + 16#64) = s.mem.read64 ((scalarLiteral base).base + 16#64) from w2,
      show out.mem.read64 ((scalarLiteral base).base + 24#64) = s.mem.read64 ((scalarLiteral base).base + 24#64) from w3]
  exact wordMatch.trans loaded

theorem scalar_pair_reference {base : Addr} {initial middle final : CPU} {p : G1 Fp}
    (start : initial.pc = base + BitVec.ofNat 64 (scalarSetupOffset false))
    (secondConstant : ScalarLiteralLoaded base middle)
    (curve : onCurve p)
    (firstResult : AmbientResult (runDecoded (scalarEntry false) initial) middle p)
    (secondResult : AmbientResult (runDecoded (scalarEntry true) middle) final (Crypto.BlsG1Mul.reference blsX p)) :
    let scalarOut := runDecoded (scalarEntry true) middle
    ∃ t : G1 Fp, pointValue final.mem (scalarOut.reg 12#5) = coordinates t ∧
      onCurve t ∧ comparison p t = G1.inSubgroup p := by
  have next : middle.pc = base + BitVec.ofNat 64 (scalarSetupOffset true) :=
    (scalar_phase_returns start firstResult).1
  have value := secondResult.value
  rw [scalar_literal_value (scalar_entry true base middle next) secondConstant] at value
  exact ⟨_,value,Crypto.BlsG1Mul.reference_on_curve blsX _ (Crypto.BlsG1Mul.reference_on_curve blsX p curve),
    fixed_round_comparison p curve⟩

#print axioms scalar_literal_value
#print axioms scalar_literal_preserved
#print axioms scalar_pair_reference

end Crypto.BlsG1InSubgroup.RISCV64
