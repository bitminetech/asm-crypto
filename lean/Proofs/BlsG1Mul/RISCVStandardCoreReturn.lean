import Proofs.BlsG1Mul.RISCVStandardInitEthLib
import Proofs.BlsG1Mul.RISCVStandardLeavePhase

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG1Double (coordinates pointValue pointRegion onCurve)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem core_return (entry s : CPU) {p : G1 Fp}
    (pc : s.pc = entry.pc + 50#64) (stack : s.reg 2#5 = entry.reg 2#5 - 544#64)
    (rights : WorkspaceRights s) (sp : (s.reg 2#5).toNat % 16 = 0)
    (code : CodeState entry s) (res : SelectionResources s) (literal : LiteralResources s)
    (dst : FinalOutputResources (addAnchor entry s))
    (original : pointValue s.mem (s.reg 20#5) = coordinates p) (curve : onCurve p)
    (valid : (savedArea entry).Valid)
    (separate : (activeStack s).Disjoint (savedArea entry))
    (outputAway : (pointRegion (s.reg 9#5)).Disjoint (savedArea entry))
    (aligned : (entry.reg 1#5).toNat % 2 = 0)
    (saved : ∀ addr, (savedArea entry).Contains addr →
      s.mem.cells addr = (writeWords entry.mem (entry.reg 2#5-112#64)
        (fun i => entry.reg (frameSlot i).register) 13).cells addr)
    (reads : ∀ i < 13,
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted s.mem = true) :
    ∃ out events q, Replay (imagesAt entry) s events out ∧ ReturnFacts entry out ∧
      out.reg 10#5 = 0#64 ∧ pointValue out.mem (s.reg 9#5) = coordinates q ∧ onCurve q ∧
      G1.projectiveEq q (G1.mulNat p (readLimbs s.mem (s.reg 18#5)).value) = true ∧
      (∀ addr, ¬(activeStack s).Contains addr → ¬(pointRegion (s.reg 9#5)).Contains addr →
        out.mem.cells addr = s.mem.cells addr) := by
  obtain ⟨mid, ev, q, path, pcMid, spMid, resultMid, status, value, curveOut, group, frame⟩ :=
    init_ethlib entry s pc rights sp code res literal dst original curve
  have savedMid (addr) (hit : (savedArea entry).Contains addr) :
      mid.mem.cells addr = (writeWords entry.mem (entry.reg 2#5-112#64)
        (fun i => entry.reg (frameSlot i).register) 13).cells addr := by
    exact (frame addr (fun h => separate addr ⟨h,hit⟩)
      (fun h => outputAway addr ⟨h,hit⟩)).trans (saved addr hit)
  have readsMid (i) (hi : i < 13) :
      (Access.read (mid.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted mid.mem = true := by
    rw [spMid]
    exact path.keeps_access _ (reads i hi)
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) i (by omega)
  have leaving := leave_phase entry mid (path.keeps_code code.loaded) (path.keeps_exec executable)
    pcMid valid (spMid.trans stack) aligned savedMid readsMid
  refine ⟨execute leave mid, ev ++ observations leave mid, q, path.append leaving.1, leaving.2.1,
    leaving.2.2.1, ?_, curveOut, group, ?_⟩
  · rw [leaving.2.2.2]
    exact value
  · intro addr away outAway
    rw [leaving.2.2.2]
    exact frame addr away outAway

#print axioms core_return
end Crypto.BlsG1Mul.Standard.RISCV64
