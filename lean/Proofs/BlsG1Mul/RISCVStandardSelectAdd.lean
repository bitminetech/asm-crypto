import Proofs.BlsG1Mul.RISCVStandardSelectionPhase
import Proofs.BlsG1Mul.RISCVStandardCopyPhase
import Proofs.BlsG1Mul.RISCVStandardAddPhase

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

theorem select_add_phase (entry s : CPU) {p acc : G1 Fp} (i : Fin 256)
    (pc : s.pc = entry.pc + 112#64) (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (rights : WorkspaceRights s) (sp : (s.reg 2#5).toNat % 16 = 0)
    (code : CodeState entry s) (res : SelectionResources s) (literal : LiteralResources s)
    (original : pointValue s.mem (s.reg 20#5) = coordinates p)
    (scratch : pointValue s.mem (s.reg 2#5 + 144#64) = coordinates (G1.zero : G1 Fp))
    (temp : pointValue s.mem (s.reg 2#5 + 288#64) = coordinates acc) :
    ∃ out events, Replay (imagesAt entry) s events out ∧
      out.pc = entry.pc + 188#64 ∧ LoopRegisters s out ∧
      pointValue out.mem (out.reg 2#5) =
        coordinates (acc.add (if (readLimbs s.mem (s.reg 18#5)).value.testBit i.val then p else G1.zero)) ∧
      WorkspaceRights out ∧ CodeState entry out ∧ SelectionResources out ∧ LiteralResources out ∧
      (∀ addr, ¬(activeStack s).Contains addr → out.mem.cells addr = s.mem.cells addr) := by
  let mid := chosen s
  obtain ⟨head, midPC, midRegs, right, left, midRights, midCode, midRes, midFrame⟩ :=
    selection_phase entry s i pc index rights sp code res original scratch temp
  have midLiteral := literal_resources_preserved entry s mid head midRegs midFrame literal
  have midSP : (mid.reg 2#5).toNat % 16 = 0 := by rw [midRegs.stack]; exact sp
  obtain ⟨out, tail, body, outPC, outRegs, value, outRights, outCode, bodyFrame⟩ :=
    add_phase entry mid midPC midRights midSP midCode left right
  have outRes := selection_resources_preserved entry mid out body outRegs midRes
  have outLiteral := literal_resources_preserved entry mid out body outRegs bodyFrame midLiteral
  have combinedRegs : LoopRegisters s out :=
    ⟨outRegs.stack.trans midRegs.stack, outRegs.result.trans midRegs.result,
      outRegs.scalar.trans midRegs.scalar, outRegs.index.trans midRegs.index,
      outRegs.point.trans midRegs.point, outRegs.literal.trans midRegs.literal⟩
  have combinedFrame (addr) (away : ¬(activeStack s).Contains addr) :
      out.mem.cells addr = s.mem.cells addr := by
    have same : activeStack mid = activeStack s := by unfold activeStack; rw [midRegs.stack]
    exact (bodyFrame addr (by rwa [same])).trans (midFrame addr away)
  refine ⟨out, _, head.append body, outPC, combinedRegs, ?_, outRights, outCode, outRes, outLiteral, combinedFrame⟩
  rw [outRegs.stack]
  exact value

#print axioms select_add_phase
end Crypto.BlsG1Mul.Standard.RISCV64
