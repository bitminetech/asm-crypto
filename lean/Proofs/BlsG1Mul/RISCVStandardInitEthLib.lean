import Proofs.BlsG1Mul.RISCVStandardInitFinal
import Proofs.BlsG1Mul.Infinity

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue pointRegion onCurve)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem init_ethlib (entry s : CPU) {p : G1 Fp}
    (pc : s.pc = entry.pc + 50#64)
    (rights : WorkspaceRights s) (sp : (s.reg 2#5).toNat % 16 = 0)
    (code : CodeState entry s) (res : SelectionResources s) (literal : LiteralResources s)
    (dst : FinalOutputResources (addAnchor entry s))
    (original : pointValue s.mem (s.reg 20#5) = coordinates p) (curve : onCurve p) :
    ∃ out events q, Replay (imagesAt entry) s events out ∧
      out.pc = entry.pc + 204#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 10#5 = 0#64 ∧
      pointValue out.mem (s.reg 9#5) = coordinates q ∧ onCurve q ∧
      G1.projectiveEq q (G1.mulNat p (readLimbs s.mem (s.reg 18#5)).value) = true ∧
      (∀ addr, ¬(activeStack s).Contains addr → ¬(pointRegion (s.reg 9#5)).Contains addr →
        out.mem.cells addr = s.mem.cells addr) := by
  let k := (readLimbs s.mem (s.reg 18#5)).value
  obtain ⟨out, events, path, next, stack, result, status, value, frame⟩ :=
    init_final entry s pc rights sp code res literal dst original (k := k) rfl
  refine ⟨out, events, Crypto.BlsG1Mul.reference k p, path, next, stack, result, status,
    value, Crypto.BlsG1Mul.reference_on_curve k p curve, ?_, frame⟩
  exact Crypto.BlsG1Mul.reference_projective_all k p (readLimbs s.mem (s.reg 18#5)).value_lt curve

#print axioms init_ethlib
end Crypto.BlsG1Mul.Standard.RISCV64
