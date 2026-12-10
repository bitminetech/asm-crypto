import Proofs.BlsG1Mul.RISCVStandardFinalPhase
import Proofs.BlsG1Mul.RISCVStandardOutputPreserved
import Proofs.BlsG1Mul.RISCVStandardPointerPreserved

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem final_ready (entry s : CPU) {p : G1 Fp}
    (pc : s.pc = entry.pc + 194#64) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (code : CodeState entry s)
    (lit : LiteralResources s) (dst : FinalOutputResources (addAnchor entry s))
    (point : pointValue s.mem (s.reg 2#5) = coordinates p) :
    ∃ out events, Replay (imagesAt entry) s events out ∧
      out.pc = entry.pc + 204#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 10#5 = 0#64 ∧
      pointValue out.mem (s.reg 9#5) = coordinates (p.add G1.zero) ∧
      (∀ addr, ¬(activeStack s).Contains addr → ¬(pointRegion (s.reg 9#5)).Contains addr →
        out.mem.cells addr = s.mem.cells addr) := by
  let call := finalEntry s
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) i (by omega)
  obtain ⟨events, path, callPC, callRA, callSP, callFirst, callSecond, callOutput, callMem⟩ :=
    final_entry entry s code.loaded executable pc
  have saved := final_entry_saved s
  have frame (addr) : call.mem.cells addr = s.mem.cells addr := by rw [callMem]
  have litCall := literal_pointers_preserved entry s call path callSP saved.2.2.2.2
    (fun addr _ => frame addr) lit
  have dstAnchor := output_anchor_preserved entry s call path callSP saved.1 saved.2.2.2.2 dst
  have dstCall : FinalOutputResources call := by
    rw [add_anchor_at_call entry call callPC] at dstAnchor
    exact dstAnchor
  exact final_phase entry s pc rights sp code litCall dstCall point

#print axioms final_ready
end Crypto.BlsG1Mul.Standard.RISCV64
