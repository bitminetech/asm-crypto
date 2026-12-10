import Proofs.BlsG1Mul.RISCVStandardSelectionPhase
import Proofs.BlsG1Mul.RISCVStandardBitTrace
import Proofs.BlsG1Mul.RISCVStandardAddPhasePair

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem select_add_pair (entry a b : CPU) {p q x y : G1 Fp} (i : Fin 256)
    (pca : a.pc = entry.pc + 112#64) (pcb : b.pc = entry.pc + 112#64)
    (ia : a.reg 19#5 = BitVec.ofNat 64 i.val) (ib : b.reg 19#5 = BitVec.ofNat 64 i.val)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (ra : SelectionResources a) (rb : SelectionResources b)
    (pa : pointValue a.mem (a.reg 20#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 20#5) = coordinates q)
    (za : pointValue a.mem (a.reg 2#5 + 144#64) = coordinates (G1.zero : G1 Fp))
    (zb : pointValue b.mem (b.reg 2#5 + 144#64) = coordinates (G1.zero : G1 Fp))
    (xa : pointValue a.mem (a.reg 2#5 + 288#64) = coordinates x)
    (yb : pointValue b.mem (b.reg 2#5 + 288#64) = coordinates y)
    (sameSP : a.reg 2#5 = b.reg 2#5)
    (sameScalar : a.reg 18#5 = b.reg 18#5)
    (samePoint : a.reg 20#5 = b.reg 20#5) :
    ∃ outA outB events, Replay (imagesAt entry) a events outA ∧ Replay (imagesAt entry) b events outB ∧
      outA.pc = entry.pc + 188#64 ∧ outB.pc = entry.pc + 188#64 ∧
      LoopRegisters a outA ∧ LoopRegisters b outB ∧
      pointValue outA.mem (outA.reg 2#5) = coordinates (x.add (if (readLimbs a.mem (a.reg 18#5)).value.testBit i.val then p else G1.zero)) ∧
      pointValue outB.mem (outB.reg 2#5) = coordinates (y.add (if (readLimbs b.mem (b.reg 18#5)).value.testBit i.val then q else G1.zero)) ∧
      (∀ addr, ¬(activeStack a).Contains addr → outA.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(activeStack b).Contains addr → outB.mem.cells addr = b.mem.cells addr) ∧
      events.length = selectionCount := by
  obtain ⟨headA, pcA, regsA, rightA, leftA, rightsA, codeA, resA, frameA⟩ :=
    selection_phase entry a i pca ia wa spa ca ra pa za xa
  obtain ⟨headB, pcB, regsB, rightB, leftB, rightsB, codeB, resB, frameB⟩ :=
    selection_phase entry b i pcb ib wb spb cb rb pb zb yb
  have spA : ((chosen a).reg 2#5).toNat % 16 = 0 := by rw [regsA.stack]; exact spa
  have spB : ((chosen b).reg 2#5).toNat % 16 = 0 := by rw [regsB.stack]; exact spb
  have sameMidSP : (chosen a).reg 2#5 = (chosen b).reg 2#5 := regsA.stack.trans (sameSP.trans regsB.stack.symm)
  obtain ⟨outA,outB,tail,pathA,pathB,outPCA,outPCB,outRegsA,outRegsB,valueA,valueB,bodyFrameA,bodyFrameB,tailCount⟩ :=
    add_phase_pair entry (chosen a) (chosen b) pcA pcB rightsA rightsB spA spB codeA codeB leftA rightA leftB rightB sameMidSP
  have sameTrace := chosen_trace_public (pca.trans pcb.symm) sameScalar (ia.trans ib.symm) sameSP samePoint i ia ib
  have combinedA : LoopRegisters a outA :=
    ⟨outRegsA.stack.trans regsA.stack, outRegsA.result.trans regsA.result,
      outRegsA.scalar.trans regsA.scalar, outRegsA.index.trans regsA.index,
      outRegsA.point.trans regsA.point, outRegsA.literal.trans regsA.literal⟩
  have combinedB : LoopRegisters b outB :=
    ⟨outRegsB.stack.trans regsB.stack, outRegsB.result.trans regsB.result,
      outRegsB.scalar.trans regsB.scalar, outRegsB.index.trans regsB.index,
      outRegsB.point.trans regsB.point, outRegsB.literal.trans regsB.literal⟩
  have frameFinalA (addr) (away : ¬(activeStack a).Contains addr) : outA.mem.cells addr = a.mem.cells addr := by
    have same : activeStack (chosen a) = activeStack a := by unfold activeStack; rw [regsA.stack]
    exact (bodyFrameA addr (by rwa [same])).trans (frameA addr away)
  have frameFinalB (addr) (away : ¬(activeStack b).Contains addr) : outB.mem.cells addr = b.mem.cells addr := by
    have same : activeStack (chosen b) = activeStack b := by unfold activeStack; rw [regsB.stack]
    exact (bodyFrameB addr (by rwa [same])).trans (frameB addr away)
  refine ⟨outA,outB,_,headA.append pathA,?_,outPCA,outPCB,combinedA,combinedB,?_,?_,frameFinalA,frameFinalB,?_⟩
  · rw [sameTrace]; exact headB.append pathB
  · rw [outRegsA.stack]; exact valueA
  · rw [outRegsB.stack]; exact valueB
  · simp only [selectionCount, List.length_append, observations_count, select_count, tailCount]

#print axioms select_add_pair
end Crypto.BlsG1Mul.Standard.RISCV64
