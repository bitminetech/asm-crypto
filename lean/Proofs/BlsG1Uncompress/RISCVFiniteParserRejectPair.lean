import Proofs.BlsG1Uncompress.RISCVLinkedReplay
import Proofs.BlsG1Uncompress.RISCVFiniteParserReject
import Proofs.BlsFpFromBytes.RISCVStandardTrace

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view)

/-- Equal rejection traces for the real caller memory on the canonical parser path. -/
theorem finite_parser_reject_paired {base : Addr} {s t : CPU} {es et : List (List Access)}
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t)
    (ps : FiniteParserPlacement base s) (pt : FiniteParserPlacement base t)
    (rs : Replay base s es (finiteParserEntered base s))
    (rt : Replay base t et (finiteParserEntered base t))
    (sameStack : s.reg 2#5 = t.reg 2#5)
    (badS : ¬(parserChild (finite_parser_caller accessS ps rs)).valid)
    (badT : ¬(parserChild (finite_parser_caller accessT pt rt)).valid) :
    ∃ events left right,
      events.length ≤ 5000 ∧ Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base)
        (finiteParserEntered base s) Crypto.BlsFpFromBytes.StandardRISCV64.rejectProgram events left ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base)
        (finiteParserEntered base t) Crypto.BlsFpFromBytes.StandardRISCV64.rejectProgram events right ∧
      left.reg 10#5 = 10#64 ∧ right.reg 10#5 = 10#64 ∧
      left.pc = parserResume base ∧ right.pc = parserResume base ∧
      left.reg 2#5 = s.reg 2#5 ∧ right.reg 2#5 = t.reg 2#5 := by
  let a := finite_parser_caller accessS ps rs
  let b := finite_parser_caller accessT pt rt
  let ca := parserChild a
  let cb := parserChild b
  have ra := finite_parser_registers base s accessS
  have rb := finite_parser_registers base t accessT
  have same : Crypto.BlsFpFromBytes.StandardRISCV64.SamePublic ca cb := by
    dsimp only [Crypto.BlsFpFromBytes.StandardRISCV64.SamePublic, ca, cb, parserChild]
    simp only [Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion,
      Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion, Crypto.BlsFp6Mul.RISCV64.view_register,
      ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1,
      rb.1, rb.2.1, rb.2.2.1, rb.2.2.2.1, sameStack, true_and]
    exact ⟨fun h => (badS h).elim, fun h => (badT h).elim⟩
  obtain ⟨ea, pa⟩ := Crypto.BlsFpFromBytes.StandardRISCV64.reject_replay ca badS
  obtain ⟨eb, pb⟩ := Crypto.BlsFpFromBytes.StandardRISCV64.reject_replay cb badT
  have eq := Crypto.BlsFpFromBytes.StandardRISCV64.public_reject same badS badT pa pb
  obtain ⟨left, la, va, _⟩ := Crypto.BlsFp6Mul.RISCV64.poly_restore_replay pa (finiteParserEntered base s) (parserChild_seen a)
  obtain ⟨right, lb, vb, _⟩ := Crypto.BlsFp6Mul.RISCV64.poly_restore_replay pb (finiteParserEntered base t) (parserChild_seen b)
  have fa := parser_reject_return a va
  have fb := parser_reject_return b vb
  rw [← eq] at lb
  exact ⟨ea, left, right, (by rw [poly_replay_length la]; decide), la, lb, fa.1, fb.1, fa.2.1.trans ra.2.2.2.1, fb.2.1.trans rb.2.2.2.1,
    fa.2.2.trans ra.2.2.1, fb.2.2.trans rb.2.2.1⟩

end Crypto.BlsG1Uncompress.RISCV64
