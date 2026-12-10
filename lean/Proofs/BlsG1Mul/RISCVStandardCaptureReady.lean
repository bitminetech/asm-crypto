import Proofs.BlsG1Mul.RISCVStandardCaptureMemory
import Proofs.BlsG1Mul.RISCVStandardCoreReturn

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (coordinates pointValue pointRegion onCurve)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure CapturedResources (s : CPU) : Prop where
  work : WorkspaceRights (captured s)
  stackAligned : ((captured s).reg 2#5).toNat % 16 = 0
  code : CodeState s (captured s)
  selection : SelectionResources (captured s)
  literal : LiteralResources (captured s)
  output : FinalOutputResources (addAnchor s (captured s))

theorem capture_return (s : CPU) {p : G1 Fp}
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt s).bytes .main) ((imagesAt s).address .main) s)
    (stackValid : (entryStack s).Valid)
    (writes : ∀ i < 13,
      (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (reads : ∀ i < 13,
      (Access.read (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (inputValid : (pointRegion (s.reg 10#5)).Valid)
    (scalarValid : (⟨s.reg 11#5, 32⟩ : Region).Valid)
    (inputAway : (savedArea s).Disjoint (pointRegion (s.reg 10#5)))
    (scalarAway : (savedArea s).Disjoint (⟨s.reg 11#5, 32⟩ : Region))
    (outputAway : (pointRegion (s.reg 12#5)).Disjoint (savedArea s))
    (aligned : (s.reg 1#5).toNat % 2 = 0)
    (resources : CapturedResources s)
    (original : pointValue s.mem (s.reg 10#5) = coordinates p) (curve : onCurve p) :
    ∃ out events q, Replay (imagesAt s) s events out ∧
      Crypto.BlsG1Double.RISCV64.ReturnFacts s out ∧ out.reg 10#5 = 0#64 ∧
      pointValue out.mem (s.reg 12#5) = coordinates q ∧ onCurve q ∧
      G1.projectiveEq q (G1.mulNat p (readLimbs s.mem (s.reg 11#5)).value) = true ∧
      (∀ addr, ¬(entryStack s).Contains addr → ¬(pointRegion (s.reg 12#5)).Contains addr →
        out.mem.cells addr = s.mem.cells addr) := by
  obtain ⟨head, path, pc, stack, result, scalar, point, literal, memory⟩ :=
    capture_path s loaded executable writes
  let mid := captured s
  have valid := saved_valid s stackValid
  have frame := capture_outside s valid memory
  have pt : pointValue mid.mem (s.reg 10#5) = pointValue s.mem (s.reg 10#5) := by
    apply Crypto.BlsG1Add.Standard.RISCV64.point_agrees _ _ _ inputValid
    intro addr hit
    exact frame addr (fun h => inputAway addr ⟨h,hit⟩)
  have sc := Crypto.P256.PointLoad.read_limbs_on scalarValid
    (fun addr hit => frame addr (fun h => scalarAway addr ⟨h,hit⟩)) 0
    (by change 0 + 32 ≤ 32; decide)
  have orig : pointValue mid.mem (mid.reg 20#5) = coordinates p := by rw [point, pt]; exact original
  have sameScalar : readLimbs mid.mem (mid.reg 18#5) = readLimbs s.mem (s.reg 11#5) := by
    rw [scalar]
    simpa using sc
  have readMid (i) (hi : i < 13) :
      (Access.read (mid.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted mid.mem = true := by
    rw [stack]
    have eq : s.reg 2#5 - 544#64 + BitVec.ofNat 64 (432 + 8 * i) =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i) := by rw [BitVec.ofNat_add]; bv_omega
    rw [eq]
    exact path.keeps_access _ (reads i hi)
  have sep := saved_disjoint_core s mid stackValid stack
  have outSep : (pointRegion (mid.reg 9#5)).Disjoint (savedArea s) := by rw [result]; exact outputAway
  obtain ⟨out, tail, q, body, returned, status, value, onCurveOut, group, frameOut⟩ :=
    core_return s mid pc stack resources.work resources.stackAligned resources.code
      resources.selection resources.literal resources.output orig curve valid sep outSep aligned
      (capture_saved s memory) readMid
  have coreInside (addr) (hit : (activeStack mid).Contains addr) : (entryStack s).Contains addr := by
    rw [core_slice s mid stack] at hit
    exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ stackValid (by change _ ≤ 2048; decide)
      (by decide) addr hit
  have saveInside (addr) (hit : (savedArea s).Contains addr) : (entryStack s).Contains addr := by
    rw [saved_slice] at hit
    exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ stackValid (by change _ ≤ 2048; decide)
      (by decide) addr hit
  refine ⟨out, head ++ tail, q, path.append body, returned, status, ?_, onCurveOut, ?_, ?_⟩
  · rwa [result] at value
  · rwa [sameScalar] at group
  · intro addr away outAway
    have o : ¬(pointRegion (mid.reg 9#5)).Contains addr := by rw [result]; exact outAway
    exact (frameOut addr (fun hit => away (coreInside addr hit)) o).trans
      (frame addr (fun hit => away (saveInside addr hit)))

#print axioms capture_return
end Crypto.BlsG1Mul.Standard.RISCV64
