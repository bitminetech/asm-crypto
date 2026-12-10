import Proofs.BlsG1Mul.RISCVStandardLoopPair
import Proofs.BlsG1Mul.RISCVStandardFinalReadyPair

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem loop_final_pair (entry a b : CPU) {p q : G1 Fp} {k l : Nat}
    (pca : a.pc = entry.pc + 78#64) (pcb : b.pc = entry.pc + 78#64)
    (ia : a.reg 19#5 = BitVec.ofNat 64 255) (ib : b.reg 19#5 = BitVec.ofNat 64 255)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (ra : SelectionResources a) (rb : SelectionResources b)
    (la : LiteralResources a) (lb : LiteralResources b)
    (da : FinalOutputResources (addAnchor entry a)) (db : FinalOutputResources (addAnchor entry b))
    (pa : pointValue a.mem (a.reg 20#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 20#5) = coordinates q)
    (za : pointValue a.mem (a.reg 2#5) = coordinates (G1.zero : G1 Fp))
    (zb : pointValue b.mem (b.reg 2#5) = coordinates (G1.zero : G1 Fp))
    (ka : (readLimbs a.mem (a.reg 18#5)).value = k)
    (kb : (readLimbs b.mem (b.reg 18#5)).value = l)
    (sameSP : a.reg 2#5 = b.reg 2#5) (sameResult : a.reg 9#5 = b.reg 9#5)
    (sameScalar : a.reg 18#5 = b.reg 18#5) (samePoint : a.reg 20#5 = b.reg 20#5)
    (sameLiteral : a.reg 21#5 = b.reg 21#5) :
    ∃ x y events, Replay (imagesAt entry) a events x ∧ Replay (imagesAt entry) b events y ∧
      x.pc = entry.pc + 204#64 ∧ y.pc = entry.pc + 204#64 ∧
      x.reg 2#5 = a.reg 2#5 ∧ y.reg 2#5 = b.reg 2#5 ∧
      x.reg 9#5 = a.reg 9#5 ∧ y.reg 9#5 = b.reg 9#5 ∧
      x.reg 10#5 = 0#64 ∧ y.reg 10#5 = 0#64 ∧
      pointValue x.mem (a.reg 9#5) = coordinates (Crypto.BlsG1Mul.reference k p) ∧
      pointValue y.mem (b.reg 9#5) = coordinates (Crypto.BlsG1Mul.reference l q) ∧
      (∀ addr, ¬(activeStack a).Contains addr → ¬(pointRegion (a.reg 9#5)).Contains addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(activeStack b).Contains addr → ¬(pointRegion (b.reg 9#5)).Contains addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = 256 * roundCount + finalCount := by
  obtain ⟨ma,mb,ev,pathA,pathB,pcA,pcB,ptrA,ptrB,valA,valB,frameA,frameB,lenLoop⟩ :=
    loop_run_pair 255 (by decide) entry a b pca pcb ia ib wa wb spa spb ca cb ra rb la lb pa pb za zb ka kb
      sameSP sameScalar samePoint sameLiteral
  have readyA := loop_ready entry a ma pathA ptrA frameA wa ca ra la spa pa ka
  have readyB := loop_ready entry b mb pathB ptrB frameB wb cb rb lb spb pb kb
  have dstA := output_anchor_preserved entry a ma pathA ptrA.stack ptrA.result ptrA.literal da
  have dstB := output_anchor_preserved entry b mb pathB ptrB.stack ptrB.result ptrB.literal db
  have spMid := ptrA.stack.trans (sameSP.trans ptrB.stack.symm)
  have resMid := ptrA.result.trans (sameResult.trans ptrB.result.symm)
  have litMid := ptrA.literal.trans (sameLiteral.trans ptrB.literal.symm)
  obtain ⟨x,y,tail,tailA,tailB,pcX,pcY,spX,spY,resX,resY,statusX,statusY,valueX,valueY,frameX,frameY,lenFinal⟩ :=
    final_ready_pair entry ma mb pcA pcB readyA.rights readyB.rights readyA.aligned readyB.aligned readyA.code readyB.code
      readyA.literal readyB.literal dstA dstB valA valB spMid resMid litMid
  have outsideA (addr) (away : ¬(activeStack a).Contains addr) (outAway : ¬(pointRegion (a.reg 9#5)).Contains addr) :
      x.mem.cells addr = a.mem.cells addr := by
    have region : activeStack ma = activeStack a := by unfold activeStack; rw [ptrA.stack]
    have target : ¬(pointRegion (ma.reg 9#5)).Contains addr := by rw [ptrA.result]; exact outAway
    exact (frameX addr (by rwa [region]) target).trans (frameA addr away)
  have outsideB (addr) (away : ¬(activeStack b).Contains addr) (outAway : ¬(pointRegion (b.reg 9#5)).Contains addr) :
      y.mem.cells addr = b.mem.cells addr := by
    have region : activeStack mb = activeStack b := by unfold activeStack; rw [ptrB.stack]
    have target : ¬(pointRegion (mb.reg 9#5)).Contains addr := by rw [ptrB.result]; exact outAway
    exact (frameY addr (by rwa [region]) target).trans (frameB addr away)
  refine ⟨x,y,ev ++ tail,pathA.append tailA,pathB.append tailB,pcX,pcY,spX.trans ptrA.stack,spY.trans ptrB.stack,
    resX.trans ptrA.result,resY.trans ptrB.result,statusX,statusY,?_,?_,outsideA,outsideB,?_⟩
  · rw [ptrA.result] at valueX; simpa only [Crypto.BlsG1Mul.reference] using valueX
  · rw [ptrB.result] at valueY; simpa only [Crypto.BlsG1Mul.reference] using valueY
  · simp only [List.length_append, lenLoop, lenFinal]

#print axioms loop_final_pair
end Crypto.BlsG1Mul.Standard.RISCV64
