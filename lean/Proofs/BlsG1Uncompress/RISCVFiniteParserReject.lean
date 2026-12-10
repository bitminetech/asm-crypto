import Proofs.BlsG1Uncompress.RISCVFiniteParserPlacement
import Proofs.BlsG1Uncompress.RISCVFiniteParserReference
import Proofs.BlsG1Uncompress.RISCVParserStandardRestore

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view)

/-- Lift the parser rejection from its restricted proof view to the real caller state. -/
theorem finite_parser_reject {base : Addr} {s : CPU} {frontEvents : List (List Access)}
    (access : FiniteCopyAccess s) (placement : FiniteParserPlacement base s)
    (run : Replay base s frontEvents (finiteParserEntered base s))
    (bad : ¬(parserChild (finite_parser_caller access placement run)).valid)
    (compressed : (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes[0] &&& 0x80 ≠ 0)
    (finite : (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes[0] &&& 0x40 = 0) :
    ∃ events out,
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base)
        (finiteParserEntered base s) Crypto.BlsFpFromBytes.StandardRISCV64.rejectProgram events out ∧
      Crypto.BlsFpFromBytes.StandardRISCV64.rejection (parserChild (finite_parser_caller access placement run)).cpu =
        view (Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base)
          (parserChild (finite_parser_caller access placement run)).cpu) out ∧
      (∀ p, ¬(Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base)
        (parserChild (finite_parser_caller access placement run)).cpu).exclusive p →
          out.mem.cells p = (finiteParserEntered base s).mem.cells p) ∧
      Crypto.BlsG1Uncompress.reference (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes = none := by
  let caller := finite_parser_caller access placement run
  obtain ⟨events, out, path, seen, frame⟩ :=
    standard_parser_reject_restore (parserChild caller) (parserChild_seen caller) bad
  exact ⟨events, out, path, seen, frame, parser_child_rejection_ethlib base s access caller bad compressed finite⟩

end Crypto.BlsG1Uncompress.RISCV64
