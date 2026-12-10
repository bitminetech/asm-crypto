import Proofs.BlsG1Mul.RISCVStandardInitPublic
import Proofs.BlsG1Mul.RISCVStandardLoopFinalPair

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem init_final_pair (entry a b : CPU) {p q : G1 Fp} {k l : Nat}
    (pca : a.pc = entry.pc + 50#64) (pcb : b.pc = entry.pc + 50#64)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (ra : SelectionResources a) (rb : SelectionResources b)
    (la : LiteralResources a) (lb : LiteralResources b)
    (da : FinalOutputResources (addAnchor entry a)) (db : FinalOutputResources (addAnchor entry b))
    (pa : pointValue a.mem (a.reg 20#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 20#5) = coordinates q)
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
      events.length = initFinalCount := by
  let ma := execute initCounter (initializedInfinity a)
  let mb := execute initCounter (initializedInfinity b)
  obtain ⟨pathA,pcA,idxA,spA,resA,scA,ptA,litA,zeroA,workA,codeA,selA,literalA,dstA,frameA⟩ :=
    init_phase_exact entry a pca wa spa ca ra la da
  obtain ⟨pathB,pcB,idxB,spB,resB,scB,ptB,litB,zeroB,workB,codeB,selB,literalB,dstB,frameB⟩ :=
    init_phase_exact entry b pcb wb spb cb rb lb db
  have inpA := selection_pointer_inputs a ma ptA scA ra frameA
  have inpB := selection_pointer_inputs b mb ptB scB rb frameB
  have alignedA : (ma.reg 2#5).toNat % 16 = 0 := by rw [spA]; exact spa
  have alignedB : (mb.reg 2#5).toNat % 16 = 0 := by rw [spB]; exact spb
  have kA : (readLimbs ma.mem (ma.reg 18#5)).value = k := by rw [inpA.2]; exact ka
  have kB : (readLimbs mb.mem (mb.reg 18#5)).value = l := by rw [inpB.2]; exact kb
  have spMid := spA.trans (sameSP.trans spB.symm)
  have resMid := resA.trans (sameResult.trans resB.symm)
  have scalarMid := scA.trans (sameScalar.trans scB.symm)
  have pointMid := ptA.trans (samePoint.trans ptB.symm)
  have literalMid := litA.trans (sameLiteral.trans litB.symm)
  obtain ⟨x,y,tail,tailA,tailB,pcX,pcY,spX,spY,resX,resY,statusX,statusY,valueX,valueY,frameX,frameY,len⟩ :=
    loop_final_pair entry ma mb pcA pcB idxA idxB workA workB alignedA alignedB codeA codeB selA selB literalA literalB dstA dstB
      (inpA.1.trans pa) (inpB.1.trans pb) zeroA zeroB kA kB spMid resMid scalarMid pointMid literalMid
  have outsideA (addr) (away : ¬(activeStack a).Contains addr) (outAway : ¬(pointRegion (a.reg 9#5)).Contains addr) :
      x.mem.cells addr = a.mem.cells addr := by
    have region : activeStack ma = activeStack a := by unfold activeStack; rw [spA]
    have target : ¬(pointRegion (ma.reg 9#5)).Contains addr := by rw [resA]; exact outAway
    exact (frameX addr (by rwa [region]) target).trans (frameA addr away)
  have outsideB (addr) (away : ¬(activeStack b).Contains addr) (outAway : ¬(pointRegion (b.reg 9#5)).Contains addr) :
      y.mem.cells addr = b.mem.cells addr := by
    have region : activeStack mb = activeStack b := by unfold activeStack; rw [spB]
    have target : ¬(pointRegion (mb.reg 9#5)).Contains addr := by rw [resB]; exact outAway
    exact (frameY addr (by rwa [region]) target).trans (frameB addr away)
  have traceEq := init_phase_public (pca.trans pcb.symm) sameSP sameLiteral
  refine ⟨x,y,_,pathA.append tailA,?_,pcX,pcY,spX.trans spA,spY.trans spB,resX.trans resA,resY.trans resB,
    statusX,statusY,?_,?_,outsideA,outsideB,?_⟩
  · rw [traceEq]; exact pathB.append tailB
  · rwa [resA] at valueX
  · rwa [resB] at valueY
  · simp only [initFinalCount, List.length_append, observations_count, copy_count, len]

#print axioms init_final_pair
end Crypto.BlsG1Mul.Standard.RISCV64
