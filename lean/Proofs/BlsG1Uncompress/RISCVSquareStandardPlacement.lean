import Proofs.BlsG1Uncompress.RISCVSquareStandardGeometry

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (scope codeRegion resultRegion leftRegion rightRegion constantRegion poolAddress)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)

structure SquareStandardPlacement (base : Addr) (s : CPU) where
  room : 80 ≤ (s.reg 2#5).toNat
  upper : (s.reg 2#5).toNat + 192 ≤ 2^64
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  workingRead : ∀ p, (squareStandardWorking s).Contains p → s.mem.canRead p 1 = true
  workingWrite : ∀ p, (squareStandardWorking s).Contains p → s.mem.canWrite p 1 = true
  image : Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions (squareStandardTarget base) s
  codeValid : (codeRegion (squareStandardTarget base)).Valid
  codeAlign : (squareStandardTarget base).toNat % 2 = 0
  executable : s.mem.canExec (squareStandardTarget base) (codeRegion (squareStandardTarget base)).bytes = true
  returnAlign : (squareStandardResume base).toNat % 2 = 0
  constantsValid : (constantRegion (squareStandardEntered base s)).Valid
  constantsAlign : (constantRegion (squareStandardEntered base s)).base.toNat % 8 = 0
  codeApart : ∀ p, (codeRegion (squareStandardTarget base)).Contains p → ¬(squareStandardWorking s).Contains p
  constantsApart : ∀ p, (constantRegion (squareStandardEntered base s)).Contains p → ¬(squareStandardWorking s).Contains p
  constantsRead : ∀ p, (constantRegion (squareStandardEntered base s)).Contains p → s.mem.canRead p 1 = true
  constants : readLimbs s.mem (poolAddress (squareStandardEntered base s)) = Crypto.BlsFpNeg.modulusWords
  inverse : s.mem.read64 (poolAddress (squareStandardEntered base s) + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  rightBound : (readLimbs s.mem (s.reg 2#5)).value < Crypto.BlsFpNeg.modulus

attribute [local irreducible] squareStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem square_standard_caller {base : Addr} {s : CPU} (h : SquareStandardPlacement base s) :
    StandardMulCaller (squareStandardTarget base) (squareStandardEntered base s) := by
  let actual := squareStandardEntered base s
  have regs := square_standard_entered base s
  have link : (squareStandardEntered base s).reg 1 = squareStandardResume base := regs.2.1
  have right : (squareStandardEntered base s).reg 11 = s.reg 2#5 := regs.2.2.2.2.1
  have regions := square_standard_geometry base s h.room h.upper
  have align := square_standard_alignment base s h.stackAlign h.upper
  have working := square_standard_working base s h.room h.upper
  have sep : ∀ p, (scope (squareStandardTarget base) actual).exclusive p → ¬(scope (squareStandardTarget base) actual).shared p := by
    intro p exclusive shared
    change (resultRegion actual).Contains p ∨ (stackRegion actual).Contains p at exclusive
    change (codeRegion (squareStandardTarget base)).Contains p ∨ (constantRegion actual).Contains p ∨
      (((leftRegion actual).Contains p ∨ (rightRegion actual).Contains p) ∧ ¬(resultRegion actual).Contains p) at shared
    rcases exclusive with out | stk
    · have inWork := working.2.2.1 p out
      rcases shared with code | constants | ⟨_, no⟩
      · exact h.codeApart p code inWork
      · exact h.constantsApart p constants inWork
      · exact no out
    · have inWork := working.2.1 p stk
      rcases shared with code | constants | ⟨left | right, _⟩
      · exact h.codeApart p code inWork
      · exact h.constantsApart p constants inWork
      · exact regions.2.2.2.2.2.1 p ⟨stk, left⟩
      · exact regions.2.2.2.2.2.2.1 p ⟨stk, right⟩
  have stackConstants : (stackRegion actual).Disjoint (constantRegion actual) := by
    intro p both
    exact h.constantsApart p both.2 (working.2.1 p both.1)
  refine {
    pc := regs.1
    code := ?_
    codeValid := h.codeValid
    codeAlign := h.codeAlign
    executable := ?_
    regions := ⟨regions.1, regions.2.1, regions.2.2.1, regions.2.2.2.1, h.constantsValid,
      regions.2.2.2.2.1, regions.2.2.2.2.2.1, regions.2.2.2.2.2.2.1, stackConstants,
      regions.2.2.2.2.2.2.2.1, regions.2.2.2.2.2.2.2.2⟩
    separated := sep
    stackAlign := align.1
    linkAlign := ?_
    leftAlign := align.2.1
    rightAlign := align.2.2.1
    resultAlign := align.2.2.2
    constantsAlign := h.constantsAlign
    leftRead := ?_
    rightRead := ?_
    constantsRead := ?_
    resultWrite := ?_
    stackRead := ?_
    stackWrite := ?_
    constants := ?_
    inverse := ?_
    rightBound := ?_ }
  · simpa only [Crypto.Poly1305.RISCV64.loaded, regs.2.2.2.2.2.2] using h.image
  · simpa only [regs.2.2.2.2.2.2] using h.executable
  · simpa only [link] using h.returnAlign
  · intro p hit; rw [regs.2.2.2.2.2.2]; exact h.workingRead p (working.2.2.2.1 p hit)
  · intro p hit; rw [regs.2.2.2.2.2.2]; exact h.workingRead p (working.2.2.2.2 p hit)
  · intro p hit; rw [regs.2.2.2.2.2.2]; exact h.constantsRead p hit
  · intro p hit; rw [regs.2.2.2.2.2.2]; exact h.workingWrite p (working.2.2.1 p hit)
  · intro p hit; rw [regs.2.2.2.2.2.2]; exact h.workingRead p (working.2.1 p hit)
  · intro p hit; rw [regs.2.2.2.2.2.2]; exact h.workingWrite p (working.2.1 p hit)
  · simpa only [regs.2.2.2.2.2.2] using h.constants
  · simpa only [regs.2.2.2.2.2.2] using h.inverse
  · simpa only [right, regs.2.2.2.2.2.2] using h.rightBound

end Crypto.BlsG1Uncompress.RISCV64
