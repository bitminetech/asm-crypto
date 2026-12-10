import Proofs.BlsG1Mul.RISCVStandardCanonical

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (coordinates pointValue)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_group_child (entry s : CPU) {p : G1 Fp}
    (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (ra : (s.reg 1#5).toNat % 2 = 0)
    (input : s.reg 10#5 = s.reg 2#5)
    (output : s.reg 11#5 = s.reg 2#5 + 288#64)
    (code : DoubleCode s) (pc : s.pc = doubleBase entry.pc)
    (point : pointValue s.mem (s.reg 2#5) = coordinates p) :
    let canonical := double_canonical s input point
    let r := double_workspace_resources s rights sp ra input output code canonical
    let c := Crypto.BlsG1Double.Standard.RISCV64.clipped r
    let sc := Crypto.BlsG1Double.Standard.RISCV64.scopeAt s
    ∃ out events, Crypto.RISCV64.Linked.Replay (imagesAt entry) s events out ∧
      Crypto.BlsG1Double.Standard.RISCV64.Transcript c (Crypto.BlsFp6Mul.RISCV64.view sc out) events ∧
      pointValue out.mem (s.reg 2#5 + 288#64) = coordinates p.double ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts s out ∧ out.reg 10#5 = 0#64 ∧
      (∀ addr, ¬sc.exclusive addr → out.mem.cells addr = s.mem.cells addr) := by
  dsimp only
  obtain ⟨out, events, path, trace, value, returned, status, frame⟩ :=
    double_workspace_child entry s rights sp ra input output code (double_canonical s input point) pc
  refine ⟨out, events, path, trace, ?_, returned, status, frame⟩
  simpa only [Crypto.BlsG1Double.reference, (Crypto.BlsG1Mul.decoded_point point).2] using value

theorem add_group_child (entry s : CPU) {p q : G1 Fp}
    (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (ra : (s.reg 1#5).toNat % 2 = 0)
    (first : s.reg 10#5 = s.reg 2#5 + 288#64)
    (second : s.reg 11#5 = s.reg 2#5 + 144#64)
    (output : s.reg 12#5 = s.reg 2#5)
    (code : AddCode s) (pc : s.pc = addBase entry.pc)
    (left : pointValue s.mem (s.reg 2#5 + 288#64) = coordinates p)
    (right : pointValue s.mem (s.reg 2#5 + 144#64) = coordinates q) :
    let canonical := add_canonical s first second left right
    let r := add_workspace_resources s rights sp ra first second output code canonical
    let c := Crypto.BlsG1Add.Standard.RISCV64.clipped r
    let sc := Crypto.BlsG1Add.Standard.RISCV64.scopeAt s
    ∃ out events, Crypto.RISCV64.Linked.Replay (imagesAt entry) s events out ∧
      Crypto.BlsG1Add.Standard.RISCV64.Transcript c (Crypto.BlsFp6Mul.RISCV64.view sc out) events ∧
      pointValue out.mem (s.reg 2#5) = coordinates (p.add q) ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts s out ∧ out.reg 10#5 = 0#64 ∧
      (∀ addr, ¬sc.exclusive addr → out.mem.cells addr = s.mem.cells addr) := by
  dsimp only
  obtain ⟨out, events, path, trace, value, returned, status, frame⟩ :=
    add_workspace_child entry s rights sp ra first second output code
      (add_canonical s first second left right) pc
  refine ⟨out, events, path, trace, ?_, returned, status, frame⟩
  simpa only [Crypto.BlsG1Add.reference, (Crypto.BlsG1Mul.decoded_point left).2,
    (Crypto.BlsG1Mul.decoded_point right).2] using value

#print axioms double_group_child
#print axioms add_group_child
end Crypto.BlsG1Mul.Standard.RISCV64
