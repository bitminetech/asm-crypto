import Proofs.BlsG1InSubgroup.RISCVEntryContext
import Proofs.BlsG1InSubgroup.RISCVScalarCompare
import Proofs.BlsG1InSubgroup.RISCVScalarFixed

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG1Double (pointValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

def StackFrame (base : Addr) (original s t : CPU) : Prop :=
  ∀ a, (scopeAt base original).protected a → ¬(fullStack original).Contains a →
    t.mem.cells a = s.mem.cells a

theorem StackFrame.trans {base : Addr} {original s t u : CPU}
    (first : StackFrame base original s t) (last : StackFrame base original t u) :
    StackFrame base original s u :=
  fun a held outside => (last a held outside).trans (first a held outside)

theorem StackFrame.point {base : Addr} {original s t : CPU}
    (frame : StackFrame base original s t) (valid : (originalPoint original).Valid)
    (apart : (fullStack original).Disjoint (originalPoint original)) :
    pointValue t.mem (original.reg 10#5) = pointValue s.mem (original.reg 10#5) := by
  have cells : RegionCells (originalPoint original) s t :=
    fun a held => frame a (.inl (.inr (.inr (.inr (.inl held))))) (fun hit => apart a ⟨hit,held⟩)
  have limb (off : Nat) (fit : off + 48 ≤ 144) :
      Crypto.BlsFp2Mul.fieldValue t.mem (original.reg 10#5 + BitVec.ofNat 64 off) =
        Crypto.BlsFp2Mul.fieldValue s.mem (original.reg 10#5 + BitVec.ofNat 64 off) := by
    let r := slice (originalPoint original) off 48
    have localCells : RegionCells r s t := by
      intro a held
      exact cells a (slice_inside _ _ _ valid fit (by decide) a held)
    have rect : r.Valid := slice_valid _ _ _ valid fit (by decide)
    exact congrArg Crypto.BlsFpNeg.Words.value (localCells.limbs rect (by change 48 ≤ 48; decide))
  have x := limb 0 (by decide)
  have y := limb 48 (by decide)
  have z := limb 96 (by decide)
  simp only [BitVec.add_zero] at x
  unfold pointValue
  rw [x,show _ = _ from y,show _ = _ from z]

theorem StackFrame.beta {base : Addr} {original s t : CPU}
    (frame : StackFrame base original s t) (valid : (betaLiteral base).Valid)
    (apart : (fullStack original).Disjoint (betaLiteral base))
    (value : FieldValue s (betaAddr base) G1.beta) :
    FieldValue t (betaAddr base) G1.beta := by
  have cells : RegionCells (betaLiteral base) s t :=
    fun a held => frame a (.inl (.inr (.inr (.inl held)))) (fun hit => apart a ⟨hit,held⟩)
  apply value.preserved
  intro j hj
  exact cells.offset valid hj

theorem StackFrame.scalar {base : Addr} {original s t : CPU}
    (frame : StackFrame base original s t) (valid : (scalarLiteral base).Valid)
    (apart : (fullStack original).Disjoint (scalarLiteral base))
    (literal : ScalarLiteralLoaded base s) :
    ScalarLiteralLoaded base t := by
  have cells : RegionCells (scalarLiteral base) s t :=
    fun a held => frame a (.inl (.inr (.inl held))) (fun hit => apart a ⟨hit,held⟩)
  have w0 := cells.word valid 0 (by change 8 ≤ 32; decide)
  have w1 := cells.word valid 8 (by change 16 ≤ 32; decide)
  have w2 := cells.word valid 16 (by change 24 ≤ 32; decide)
  have w3 := cells.word valid 24 (by change 32 ≤ 32; decide)
  simp only [BitVec.add_zero] at w0
  change readLimbs t.mem (scalarLiteral base).base = _
  unfold readLimbs
  rw [w0,show _ = _ from w1,show _ = _ from w2,show _ = _ from w3]
  exact literal

#print axioms StackFrame.point
#print axioms StackFrame.beta
#print axioms StackFrame.scalar

end Crypto.BlsG1InSubgroup.RISCV64
