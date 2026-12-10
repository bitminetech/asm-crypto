import Proofs.BlsG1Mul.RISCVStandardSelectionPreserved
import Proofs.BlsG1Mul.RISCVStandardSelectOutside

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem selection_phase (entry s : CPU) {p acc : G1 Fp} (i : Fin 256)
    (pc : s.pc = entry.pc + 112#64) (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (rights : WorkspaceRights s) (sp : (s.reg 2#5).toNat % 16 = 0)
    (code : CodeState entry s) (res : SelectionResources s)
    (original : pointValue s.mem (s.reg 20#5) = coordinates p)
    (scratch : pointValue s.mem (s.reg 2#5 + 144#64) = coordinates (G1.zero : G1 Fp))
    (temp : pointValue s.mem (s.reg 2#5 + 288#64) = coordinates acc) :
    let t := chosen s
    Replay (imagesAt entry) s
      (Crypto.X25519.Invert.RISCV64.observations bitArgs s ++
        selectTrace (Crypto.X25519.Invert.RISCV64.execute bitArgs s) 18) t ∧
    t.pc = entry.pc + 178#64 ∧ LoopRegisters s t ∧
    pointValue t.mem (t.reg 2#5 + 144#64) =
      coordinates (if (readLimbs s.mem (s.reg 18#5)).value.testBit i.val then p else G1.zero) ∧
    pointValue t.mem (t.reg 2#5 + 288#64) = coordinates acc ∧
    WorkspaceRights t ∧ CodeState entry t ∧ SelectionResources t ∧
    (∀ addr, ¬(activeStack s).Contains addr → t.mem.cells addr = s.mem.cells addr) := by
  let t := chosen s
  have grants := selection_grants s rights sp res i
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) j (by omega)
  have path := chosen_replay entry s code.loaded executable pc i index grants.1 grants.2.2.2.2
  have regs := chosen_saved s i index
  have selected := chosen_point s i index grants.2.1 grants.2.2.1 grants.2.2.2.1
  have scratchInside (addr) (hit : (scratchRegion s).Contains addr) : (activeStack s).Contains addr :=
    addend_inside s rights.valid addr hit
  have frame (addr) (away : ¬(activeStack s).Contains addr) : t.mem.cells addr = s.mem.cells addr :=
    chosen_outside s i index grants.2.1 grants.2.2.1 grants.2.2.2.1 addr
      (fun hit => away (scratchInside addr hit))
  have nextPC : t.pc = entry.pc + 178#64 := by
    let mid := Crypto.X25519.Invert.RISCV64.execute bitArgs s
    have bit := bit_effect s i index
    have reg := prefix_registers mid bit.2.2.1 18 (by decide)
    change (selectPrefix mid 18).pc = _
    rw [reg.pc, bit.2.2.2.2.2, pc]
    simp only [show ¬18 < 18 by decide, if_neg]
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have tempSame : pointValue t.mem (s.reg 2#5 + 288#64) =
      pointValue s.mem (s.reg 2#5 + 288#64) := by
    have shape := workspace_shape s rights.valid
    apply Crypto.BlsG1Add.Standard.RISCV64.point_agrees _ _ _ shape.temporaryValid
    intro addr hit
    apply chosen_outside s i index grants.2.1 grants.2.2.1 grants.2.2.2.1
    intro scratchHit
    exact shape.addendTemporary addr ⟨scratchHit, hit⟩
  have nextRights := workspace_rights_preserved entry s t path rights regs.stack
  have nextCode := code_state_preserved entry s t path regs.stack frame code
  have nextRes := selection_resources_preserved entry s t path regs res
  refine ⟨path, nextPC, regs, ?_, ?_, nextRights, nextCode, nextRes, frame⟩
  · rw [regs.stack, selected, original, scratch]
    split <;> rfl
  · rw [regs.stack, tempSame]
    exact temp

#print axioms selection_phase
end Crypto.BlsG1Mul.Standard.RISCV64
