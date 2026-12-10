import Proofs.BlsG1Uncompress.RISCVFiniteParserPlacement
import Proofs.BlsG1Uncompress.RISCVParserStandardRestore
import Proofs.BlsFpFromBytes.RISCVStandardPrepared

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view)

/-- The parser acceptance path and its actual multiply execute on the full caller memory. -/
theorem finite_parser_accept {base : Addr} {s : CPU} {frontEvents : List (List Access)}
    (access : FiniteCopyAccess s) (placement : FiniteParserPlacement base s)
    (run : Replay base s frontEvents (finiteParserEntered base s))
    (valid : (parserChild (finite_parser_caller access placement run)).valid) :
    ∃ a b d first second out,
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base)
        (finiteParserEntered base s) Crypto.BlsFpFromBytes.StandardRISCV64.transfer a first ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpMul.Standard.riscvInstructions
        (Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base)) first
        Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode b second ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base) second
        (Crypto.BlsFpFromBytes.StandardRISCV64.tail 0) d out ∧
      Crypto.BlsFpFromBytes.StandardRISCV64.finished (parserChild (finite_parser_caller access placement run)).cpu =
        view (Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base)
          (parserChild (finite_parser_caller access placement run)).cpu) out ∧
      (∀ p, ¬(Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base)
        (parserChild (finite_parser_caller access placement run)).cpu).exclusive p →
          out.mem.cells p = (finiteParserEntered base s).mem.cells p) := by
  let caller := finite_parser_caller access placement run
  let child := parserChild caller
  have ready := Crypto.BlsFpFromBytes.StandardRISCV64.call_ready child valid
  obtain ⟨w, returned⟩ := ready.native_mul
  obtain ⟨a, b, d, path⟩ := Crypto.BlsFpFromBytes.StandardRISCV64.accept_replay child valid ready w returned
  obtain ⟨first, second, out, pre, inner, tail, seen, frame⟩ :=
    standard_parser_accept_restore child path (parserChild_seen caller)
  exact ⟨a, b, d, first, second, out, pre, inner, tail, seen, frame⟩

end Crypto.BlsG1Uncompress.RISCV64
