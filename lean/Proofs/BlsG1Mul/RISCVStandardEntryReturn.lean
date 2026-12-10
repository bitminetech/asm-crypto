import Proofs.BlsG1Mul.RISCVStandardEntryCode
import Proofs.BlsG1Mul.RISCVStandardEntryStackAccess

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue pointRegion onCurve)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.BlsFp12Conjugate (slice_inside)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem entry_return (s : CPU) {p : G1 Fp}
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem)
    (grants : ImageGrants s s) (stack : EntryStackRights s)
    (stackAligned : (s.reg 2#5).toNat % 16 = 0)
    (linkAligned : (s.reg 1#5).toNat % 2 = 0)
    (inputs : EntryInputs s) (literal : EntryLiteral s)
    (output : EntryOutput (addBase s.pc) s) (child : EntryChildCode s)
    (original : pointValue s.mem (s.reg 10#5) = coordinates p) (curve : onCurve p) :
    ∃ out events q, Replay (imagesAt s) s events out ∧
      Crypto.BlsG1Double.RISCV64.ReturnFacts s out ∧ out.reg 10#5 = 0#64 ∧
      pointValue out.mem (s.reg 12#5) = coordinates q ∧ onCurve q ∧
      G1.projectiveEq q (G1.mulNat p (readLimbs s.mem (s.reg 11#5)).value) = true ∧
      (∀ addr, ¬(entryStack s).Contains addr → ¬(pointRegion (s.reg 12#5)).Contains addr →
        out.mem.cells addr = s.mem.cells addr) := by
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt s).bytes .main) ((imagesAt s).address .main) s := by
    refine ⟨grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (grants.executable .main) i (by omega)
  have windows := entry_saved_windows s stack stackAligned
  obtain ⟨events, path, pc, sp, dst, sc, pt, lit, mem⟩ :=
    capture_path s loaded executable windows.2
  have litAddr : (captured s).reg 21#5 = (entryLiteral s).base := lit
  have savedInside (addr) (hit : (savedArea s).Contains addr) : (entryStack s).Contains addr := by
    rw [saved_slice] at hit
    exact slice_inside _ _ _ stack.valid (by change _ ≤ 2048; decide) (by decide) addr hit
  have inputAway : (savedArea s).Disjoint (pointRegion (s.reg 10#5)) := by
    intro addr both
    exact inputs.pointAway addr ⟨savedInside addr both.1,both.2⟩
  have scalarAway : (savedArea s).Disjoint ⟨s.reg 11#5, 32⟩ := by
    intro addr both
    exact inputs.scalarAway addr ⟨savedInside addr both.1,both.2⟩
  have outputAway : (pointRegion (s.reg 12#5)).Disjoint (savedArea s) := by
    intro addr both
    exact output.stackAway addr ⟨savedInside addr both.2,both.1⟩
  have frame := capture_outside s (saved_valid s stack.valid) mem
  have work := captured_workspace s path sp stack
  have spAligned := captured_stack_aligned s sp stackAligned
  have code := captured_code s path sp frame loaded grants child
  have sel := captured_selection s path sp pt sc stack.valid inputs
  have literalOut := captured_literal s path sp litAddr mem stack.valid literal
  have outputOut := captured_output s path sp dst litAddr stack.valid output
  let res : CapturedResources s := ⟨work, spAligned, code, sel, literalOut, outputOut⟩
  exact capture_return s loaded executable stack.valid windows.2 windows.1 inputs.pointRead.valid
    inputs.scalarRead.valid inputAway scalarAway outputAway linkAligned res original curve

#print axioms entry_return
end Crypto.BlsG1Mul.Standard.RISCV64
