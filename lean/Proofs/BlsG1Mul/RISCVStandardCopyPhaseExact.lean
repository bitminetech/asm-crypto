import Proofs.BlsG1Mul.RISCVStandardCopyInfinityExact
import Proofs.BlsG1Mul.RISCVStandardLiteralResources
import Proofs.BlsG1Mul.RISCVStandardCopyOutside

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem copy_phase_exact (entry s : CPU) {acc : G1 Fp}
    (pc : s.pc = entry.pc + 86#64) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (code : CodeState entry s)
    (selection : SelectionResources s) (literal : LiteralResources s)
    (temp : pointValue s.mem (s.reg 2#5 + 288#64) = coordinates acc) :
    Replay (imagesAt entry) s (Crypto.X25519.Invert.RISCV64.observations copyArgs s ++ copyTrace (Crypto.X25519.Invert.RISCV64.execute copyArgs s) 18) (copiedInfinity s) ∧
      (copiedInfinity s).pc = entry.pc + 112#64 ∧ LoopRegisters s (copiedInfinity s) ∧
      pointValue (copiedInfinity s).mem ((copiedInfinity s).reg 2#5 + 144#64) = coordinates (G1.zero : G1 Fp) ∧
      pointValue (copiedInfinity s).mem ((copiedInfinity s).reg 2#5 + 288#64) = coordinates acc ∧
      WorkspaceRights (copiedInfinity s) ∧ CodeState entry (copiedInfinity s) ∧
      SelectionResources (copiedInfinity s) ∧ LiteralResources (copiedInfinity s) ∧
      (∀ addr, ¬(activeStack s).Contains addr → (copiedInfinity s).mem.cells addr = s.mem.cells addr) := by
  let t := copiedInfinity s
  have grants := literal_grants s rights sp literal
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) j (by omega)
  obtain ⟨path, value, nextPC, stack, result, scalar, index, point, literalReg⟩ :=
    copy_infinity_exact entry s code.loaded executable pc literal.loaded grants.1 grants.2.1 grants.2.2.1 grants.2.2.2
  have regs : LoopRegisters s t := ⟨stack, result, scalar, index, point, literalReg⟩
  have frame (addr) (away : ¬(activeStack s).Contains addr) : t.mem.cells addr = s.mem.cells addr := by
    apply copied_infinity_frame s grants.1 grants.2.1 grants.2.2.1
    intro hit
    exact away (addend_inside s rights.valid addr hit)
  have tempSame : pointValue t.mem (s.reg 2#5 + 288#64) =
      pointValue s.mem (s.reg 2#5 + 288#64) := by
    have shape := workspace_shape s rights.valid
    apply Crypto.BlsG1Add.Standard.RISCV64.point_agrees _ _ _ shape.temporaryValid
    intro addr hit
    apply copied_infinity_frame s grants.1 grants.2.1 grants.2.2.1
    intro scratchHit
    exact shape.addendTemporary addr ⟨scratchHit, hit⟩
  refine ⟨path, nextPC, regs, ?_, ?_, ?_, ?_, ?_, ?_, frame⟩
  · rw [regs.stack]; exact value
  · rw [regs.stack, tempSame]; exact temp
  · exact workspace_rights_preserved entry s t path rights regs.stack
  · exact code_state_preserved entry s t path regs.stack frame code
  · exact selection_resources_preserved entry s t path regs selection
  · exact literal_resources_preserved entry s t path regs frame literal

#print axioms copy_phase_exact
end Crypto.BlsG1Mul.Standard.RISCV64
