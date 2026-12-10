import Proofs.BlsG1Mul.RISCVStandardSelectAdd

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem round_body (entry s : CPU) {p acc : G1 Fp} (i : Fin 256)
    (pc : s.pc = entry.pc + 78#64) (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (rights : WorkspaceRights s) (sp : (s.reg 2#5).toNat % 16 = 0)
    (code : CodeState entry s) (res : SelectionResources s) (literal : LiteralResources s)
    (original : pointValue s.mem (s.reg 20#5) = coordinates p)
    (current : pointValue s.mem (s.reg 2#5) = coordinates acc) :
    ∃ out events, Replay (imagesAt entry) s events out ∧
      out.pc = entry.pc + 188#64 ∧ LoopRegisters s out ∧
      pointValue out.mem (out.reg 2#5) =
        coordinates (Crypto.BlsG1Mul.round (readLimbs s.mem (s.reg 18#5)).value i.val p acc) ∧
      pointValue out.mem (out.reg 20#5) = coordinates p ∧
      readLimbs out.mem (out.reg 18#5) = readLimbs s.mem (s.reg 18#5) ∧
      WorkspaceRights out ∧ CodeState entry out ∧ SelectionResources out ∧ LiteralResources out ∧
      (∀ addr, ¬(activeStack s).Contains addr → out.mem.cells addr = s.mem.cells addr) := by
  obtain ⟨a, evA, pathA, pcA, regsA, valA, rightsA, codeA, frameA⟩ :=
    double_phase entry s pc rights sp code current
  have resA := selection_resources_preserved entry s a pathA regsA res
  have litA := literal_resources_preserved entry s a pathA regsA frameA literal
  have inputsA := selection_inputs_preserved s a regsA res frameA
  have origA : pointValue a.mem (a.reg 20#5) = coordinates p := inputsA.1.trans original
  have accA : pointValue a.mem (a.reg 2#5 + 288#64) = coordinates acc.double := by
    rw [regsA.stack]; exact valA
  have spA : (a.reg 2#5).toNat % 16 = 0 := by rw [regsA.stack]; exact sp
  obtain ⟨evB, pathB, pcB, regsB, zeroB, accB, rightsB, codeB, resB, litB, frameB⟩ :=
    copy_phase entry a pcA rightsA spA codeA resA litA accA
  let b := copiedInfinity a
  have inputsB := selection_inputs_preserved a b regsB resA frameB
  have origB : pointValue b.mem (b.reg 20#5) = coordinates p := inputsB.1.trans origA
  have spB : (b.reg 2#5).toNat % 16 = 0 := by rw [regsB.stack]; exact spA
  have indexB : b.reg 19#5 = BitVec.ofNat 64 i.val := by rw [regsB.index, regsA.index, index]
  obtain ⟨out, evC, pathC, pcC, regsC, value, rightsC, codeC, resC, litC, frameC⟩ :=
    select_add_phase entry b i pcB indexB rightsB spB codeB resB litB origB zeroB accB
  have inputsC := selection_inputs_preserved b out regsC resB frameC
  have combined : LoopRegisters s out :=
    ⟨regsC.stack.trans (regsB.stack.trans regsA.stack),
      regsC.result.trans (regsB.result.trans regsA.result),
      regsC.scalar.trans (regsB.scalar.trans regsA.scalar),
      regsC.index.trans (regsB.index.trans regsA.index),
      regsC.point.trans (regsB.point.trans regsA.point),
      regsC.literal.trans (regsB.literal.trans regsA.literal)⟩
  have sameB : activeStack b = activeStack s := by
    unfold activeStack
    rw [regsB.stack, regsA.stack]
  have sameA : activeStack a = activeStack s := by unfold activeStack; rw [regsA.stack]
  have frame (addr) (away : ¬(activeStack s).Contains addr) : out.mem.cells addr = s.mem.cells addr :=
    (frameC addr (by rwa [sameB])).trans ((frameB addr (by rwa [sameA])).trans (frameA addr away))
  have scalar : readLimbs b.mem (b.reg 18#5) = readLimbs s.mem (s.reg 18#5) :=
    inputsB.2.trans inputsA.2
  refine ⟨out, evA ++ evB ++ evC, (pathA.append pathB).append pathC, pcC, combined, ?_,
    inputsC.1.trans origB, inputsC.2.trans scalar, rightsC, codeC, resC, litC, frame⟩
  rw [scalar] at value
  exact value

#print axioms round_body
end Crypto.BlsG1Mul.Standard.RISCV64
