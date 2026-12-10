import Proofs.BlsG1Mul.RISCVStandardCaptureInfo
import Proofs.BlsG1Mul.RISCVStandardCapturePublic
import Proofs.BlsG1Mul.RISCVStandardCoreReturnPairBases

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG1Double (coordinates pointValue pointRegion onCurve)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem capture_return_pair (a b : CPU) {p q : G1 Fp}
    (infoA : CaptureInfo a p) (infoB : CaptureInfo b q)
    (resA : CapturedResources a) (resB : CapturedResources b)
    (stackA : (entryStack a).Valid) (stackB : (entryStack b).Valid)
    (outA : (pointRegion (a.reg 12#5)).Disjoint (savedArea a))
    (outB : (pointRegion (b.reg 12#5)).Disjoint (savedArea b))
    (alignA : (a.reg 1#5).toNat % 2 = 0) (alignB : (b.reg 1#5).toNat % 2 = 0)
    (curveA : onCurve p) (curveB : onCurve q)
    (samePC : a.pc = b.pc) (sameSP : a.reg 2#5 = b.reg 2#5)
    (sameResult : a.reg 12#5 = b.reg 12#5) (sameScalar : a.reg 11#5 = b.reg 11#5)
    (samePoint : a.reg 10#5 = b.reg 10#5) :
    ∃ x y events, Replay (imagesAt a) a events x ∧ Replay (imagesAt a) b events y ∧
      ReturnFacts a x ∧ ReturnFacts b y ∧ x.reg 10#5 = 0#64 ∧ y.reg 10#5 = 0#64 ∧
      pointValue x.mem (a.reg 12#5) = coordinates (Crypto.BlsG1Mul.reference (readLimbs a.mem (a.reg 11#5)).value p) ∧
      pointValue y.mem (b.reg 12#5) = coordinates (Crypto.BlsG1Mul.reference (readLimbs b.mem (b.reg 11#5)).value q) ∧
      G1.projectiveEq (Crypto.BlsG1Mul.reference (readLimbs a.mem (a.reg 11#5)).value p)
        (G1.mulNat p (readLimbs a.mem (a.reg 11#5)).value) = true ∧
      G1.projectiveEq (Crypto.BlsG1Mul.reference (readLimbs b.mem (b.reg 11#5)).value q)
        (G1.mulNat q (readLimbs b.mem (b.reg 11#5)).value) = true ∧
      (∀ addr, ¬(entryStack a).Contains addr → ¬(pointRegion (a.reg 12#5)).Contains addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(entryStack b).Contains addr → ¬(pointRegion (b.reg 12#5)).Contains addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = traceCount := by
  have imageEq := images_public a b samePC
  have pathB : Replay (imagesAt a) b (observations (span 0 14) b ++ observations enterPointers (execute (span 0 14) b)) (captured b) := by rw [imageEq]; exact infoB.path
  have codeB : CodeState a (captured b) := (code_public a b (captured b) samePC).mpr resB.code
  have anchorEq : addAnchor a (captured b) = addAnchor b (captured b) := by simp [addAnchor, samePC]
  have dstB : FinalOutputResources (addAnchor a (captured b)) := by rw [anchorEq]; exact resB.output
  have pcB : (captured b).pc = a.pc + 50#64 := by rw [samePC]; exact infoB.pc
  have sameDst := infoA.result.trans (sameResult.trans infoB.result.symm)
  have sameSc := infoA.scalar.trans (sameScalar.trans infoB.scalar.symm)
  have samePt := infoA.point.trans (samePoint.trans infoB.point.symm)
  have sameLit : (captured a).reg 21#5 = (captured b).reg 21#5 := by rw [infoA.literal, infoB.literal, samePC]
  have outputA : (pointRegion ((captured a).reg 9#5)).Disjoint (savedArea a) := by rw [infoA.result]; exact outA
  have outputB : (pointRegion ((captured b).reg 9#5)).Disjoint (savedArea b) := by rw [infoB.result]; exact outB
  obtain ⟨x,y,tail,tailA,tailB,retA,retB,statusA,statusB,valueA,valueB,groupA,groupB,frameA,frameB,len⟩ :=
    core_return_pair_bases a b (captured a) (captured b) samePC sameSP infoA.pc pcB infoA.stack infoB.stack
      resA.work resB.work resA.stackAligned resB.stackAligned resA.code codeB resA.selection resB.selection
      resA.literal resB.literal resA.output dstB infoA.original infoB.original curveA curveB sameDst sameSc samePt sameLit
      infoA.valid infoB.valid infoA.separate infoB.separate outputA outputB alignA alignB infoA.saved infoB.saved infoA.reads infoB.reads
  have insideA (addr) (hit : (activeStack (captured a)).Contains addr) : (entryStack a).Contains addr := by
    rw [core_slice a (captured a) infoA.stack] at hit
    exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ stackA (by change _ ≤ 2048; decide) (by decide) addr hit
  have insideB (addr) (hit : (activeStack (captured b)).Contains addr) : (entryStack b).Contains addr := by
    rw [core_slice b (captured b) infoB.stack] at hit
    exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ stackB (by change _ ≤ 2048; decide) (by decide) addr hit
  have savedInsideA (addr) (hit : (savedArea a).Contains addr) : (entryStack a).Contains addr := by
    rw [saved_slice] at hit
    exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ stackA (by change _ ≤ 2048; decide) (by decide) addr hit
  have savedInsideB (addr) (hit : (savedArea b).Contains addr) : (entryStack b).Contains addr := by
    rw [saved_slice] at hit
    exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ stackB (by change _ ≤ 2048; decide) (by decide) addr hit
  have traceEq := capture_public samePC sameSP
  refine ⟨x,y,_,infoA.path.append tailA,?_,retA,retB,statusA,statusB,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [traceEq]; exact pathB.append tailB
  · rw [infoA.result, infoA.scalarValue] at valueA; exact valueA
  · rw [infoB.result, infoB.scalarValue] at valueB; exact valueB
  · rw [infoA.scalarValue] at groupA; exact groupA
  · rw [infoB.scalarValue] at groupB; exact groupB
  · intro addr away target
    have o : ¬(pointRegion ((captured a).reg 9#5)).Contains addr := by rw [infoA.result]; exact target
    exact (frameA addr (fun hit => away (insideA addr hit)) o).trans (infoA.frame addr (fun hit => away (savedInsideA addr hit)))
  · intro addr away target
    have o : ¬(pointRegion ((captured b).reg 9#5)).Contains addr := by rw [infoB.result]; exact target
    exact (frameB addr (fun hit => away (insideB addr hit)) o).trans (infoB.frame addr (fun hit => away (savedInsideB addr hit)))
  · simp only [traceCount, List.length_append, observations_count, len]

#print axioms capture_return_pair
end Crypto.BlsG1Mul.Standard.RISCV64
