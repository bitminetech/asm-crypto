import Proofs.BlsG1Uncompress.RISCVSquareStandardCall

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (scope leftRegion resultRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)

theorem square_preserves_input {base : Addr} {s out : CPU} (h : SquareStandardPlacement base s)
    (frame : ∀ p, ¬(scope (squareStandardTarget base) (mulChild (square_standard_caller h)).cpu).exclusive p →
      out.mem.cells p = (squareStandardEntered base s).mem.cells p) :
    readLimbs out.mem (s.reg 2#5) = readLimbs s.mem (s.reg 2#5) := by
  let actual := squareStandardEntered base s
  have regs := square_standard_entered base s
  have regions := square_standard_geometry base s h.room h.upper
  have sameScope : scope (squareStandardTarget base) (mulChild (square_standard_caller h)).cpu = scope (squareStandardTarget base) actual := by
    change scope (squareStandardTarget base) (Crypto.BlsFp6Mul.RISCV64.view (scope (squareStandardTarget base) actual) actual) = _
    exact mul_scope_view _ _
  have input : (leftRegion actual).base = s.reg 2#5 := by
    change actual.reg 10 = _
    exact regs.2.2.2.1
  have cells (p : Addr) (held : (leftRegion actual).Contains p) : out.mem.cells p = s.mem.cells p := by
    have offResult : ¬(resultRegion actual).Contains p := fun x => regions.2.2.2.2.2.2.2.1 p ⟨x, held⟩
    have offStack : ¬(stackRegion actual).Contains p := fun x => regions.2.2.2.2.2.1 p ⟨x, held⟩
    have no : ¬(scope (squareStandardTarget base) (mulChild (square_standard_caller h)).cpu).exclusive p := by
      rw [sameScope]
      change ¬((resultRegion actual).Contains p ∨ (stackRegion actual).Contains p)
      exact fun hit => hit.elim offResult offStack
    exact (frame p no).trans (congrArg (fun m => m.cells p) regs.2.2.2.2.2.2)
  have word (off : Nat) (fits : off + 8 ≤ 48) :
      out.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 off) = s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 off) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    apply cells
    rw [← input, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ regions.2.2.1 _ (by change off + i.val < 48; have := i.isLt; omega)
  have first := word 0 (by decide)
  simp only [BitVec.add_zero] at first
  simp only [readLimbs]
  rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide), word 40 (by decide)]

end Crypto.BlsG1Uncompress.RISCV64
