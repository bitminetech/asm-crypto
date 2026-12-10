import Proofs.BlsG1Mul.RISCVStandardInitInfinityExact
import Proofs.BlsG1Mul.RISCVStandardInitGrants
import Proofs.BlsG1Mul.RISCVStandardInitOutside
import Proofs.BlsG1Mul.RISCVStandardInitCounter
import Proofs.BlsG1Mul.RISCVStandardOutputPreserved
import Proofs.BlsG1Mul.RISCVStandardPointerPreserved

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG1Double (coordinates pointValue)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem init_phase_exact (entry s : CPU)
    (pc : s.pc = entry.pc + 50#64) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (code : CodeState entry s)
    (res : SelectionResources s) (literal : LiteralResources s)
    (dst : FinalOutputResources (addAnchor entry s)) :
    let out := execute initCounter (initializedInfinity s)
    Replay (imagesAt entry) s (observations initArgs s ++ copyTrace (execute initArgs s) 18 ++ observations initCounter (initializedInfinity s)) out ∧
      out.pc = entry.pc + 78#64 ∧ out.reg 19#5 = 255#64 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.reg 18#5 = s.reg 18#5 ∧ out.reg 20#5 = s.reg 20#5 ∧ out.reg 21#5 = s.reg 21#5 ∧
      pointValue out.mem (out.reg 2#5) = coordinates (G1.zero : G1 Fp) ∧
      WorkspaceRights out ∧ CodeState entry out ∧ SelectionResources out ∧ LiteralResources out ∧
      FinalOutputResources (addAnchor entry out) ∧
      (∀ addr, ¬(activeStack s).Contains addr → out.mem.cells addr = s.mem.cells addr) := by
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) i (by omega)
  have grants := init_grants s rights sp literal
  obtain ⟨path, zero, pcMid, stack, result, scalar, index, point, lit⟩ :=
    initialize_infinity_exact entry s code.loaded executable pc literal.loaded grants.1 grants.2.1 grants.2.2.1 grants.2.2.2
  let mid := initializedInfinity s
  have frame (addr) (away : ¬(activeStack s).Contains addr) : mid.mem.cells addr = s.mem.cells addr := by
    apply initialized_infinity_frame s grants.1 grants.2.1 grants.2.2.1
    intro hit
    exact away (acc_inside s rights.valid addr hit)
  have work := workspace_rights_preserved entry s mid path rights stack
  have codeMid := code_state_preserved entry s mid path stack frame code
  have resMid := selection_pointers_preserved entry s mid path stack scalar point res
  have litMid := literal_pointers_preserved entry s mid path stack lit frame literal
  have dstMid := output_anchor_preserved entry s mid path stack result lit dst
  have execMid : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) mid := by
    refine ⟨codeMid.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (codeMid.grants.executable .main) i (by omega)
  let out := execute initCounter mid
  have tail := init_counter_replay entry mid codeMid.loaded execMid pcMid
  have effect := init_counter_effect mid
  have stackOut : out.reg 2#5 = mid.reg 2#5 := effect.2.2.2 2#5 (by decide)
  have resultOut : out.reg 9#5 = mid.reg 9#5 := effect.2.2.2 9#5 (by decide)
  have scalarOut : out.reg 18#5 = mid.reg 18#5 := effect.2.2.2 18#5 (by decide)
  have pointOut : out.reg 20#5 = mid.reg 20#5 := effect.2.2.2 20#5 (by decide)
  have litOut : out.reg 21#5 = mid.reg 21#5 := effect.2.2.2 21#5 (by decide)
  have memOut : out.mem = mid.mem := effect.2.2.1
  have frameTail (addr) : out.mem.cells addr = mid.mem.cells addr := by rw [memOut]
  have workOut := workspace_rights_preserved entry mid out tail work stackOut
  have codeOut := code_state_preserved entry mid out tail stackOut (fun addr _ => frameTail addr) codeMid
  have resOut := selection_pointers_preserved entry mid out tail stackOut scalarOut pointOut resMid
  have literalOut := literal_pointers_preserved entry mid out tail stackOut litOut (fun addr _ => frameTail addr) litMid
  have dstOut := output_anchor_preserved entry mid out tail stackOut resultOut litOut dstMid
  refine ⟨path.append tail, ?_, effect.2.1,
    stackOut.trans stack, resultOut.trans result, scalarOut.trans scalar, pointOut.trans point,
    litOut.trans lit, ?_, workOut, codeOut, resOut, literalOut, dstOut, ?_⟩
  · rw [effect.1, pcMid, BitVec.add_assoc]
    rfl
  · rw [memOut, stackOut, stack]
    exact zero
  · intro addr away
    exact (frameTail addr).trans (frame addr away)

#print axioms init_phase_exact
end Crypto.BlsG1Mul.Standard.RISCV64
