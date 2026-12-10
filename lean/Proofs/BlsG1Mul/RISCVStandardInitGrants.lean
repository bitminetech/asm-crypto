import Proofs.BlsG1Mul.RISCVStandardLiteralResources

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem init_grants (s : CPU) (work : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (res : LiteralResources s) :
    (⟨s.reg 2#5, 144⟩ : Region).Valid ∧ (literalRegion s).Valid ∧
    (⟨s.reg 2#5, 144⟩ : Region).Disjoint (literalRegion s) ∧
    ∀ j < 18,
      (Access.read (s.reg 21#5 + BitVec.ofNat 64 (8 * j)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 2#5 + BitVec.ofNat 64 (8 * j)) .double).permitted s.mem = true := by
  have shape := workspace_shape s work.valid
  have apart : (accumulator s).Disjoint (literalRegion s) := by
    intro p both
    exact res.apart p ⟨acc_inside s work.valid p both.1, both.2⟩
  refine ⟨shape.accValid, res.readable.valid, apart, ?_⟩
  intro j hj
  have fit : 8 * j + 8 ≤ 144 := by omega
  have wr := (workspace_windows s work sp).accWrite (8 * j) (by omega) fit
  have rd := Crypto.P256.PointAdd.RISCV64.read64_granted s.mem (literalRegion s)
    res.readable res.aligned (8 * j) (by omega) fit
  exact ⟨by simpa [literalRegion] using rd,
    by simpa [accumulator, Crypto.BlsG1Double.pointRegion] using wr⟩

#print axioms init_grants
end Crypto.BlsG1Mul.Standard.RISCV64
