import Proofs.BlsG1Uncompress.RISCVParserStandardView
import Proofs.BlsFpFromBytes.RISCVStandardReject
import Proofs.BlsFpFromBytes.RISCVStandardPath
import Proofs.BlsFp6Mul.RISCVPolyViewReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view poly_restore_replay)
open Crypto.Poly1305.RISCV64 (Replay)

theorem standard_parser_reject_restore {base : Addr} {actual : CPU}
    (c : Crypto.BlsFpFromBytes.StandardRISCV64.Invocation base)
    (seen : c.cpu = view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base c.cpu) actual) (bad : ¬c.valid) :
    ∃ events out,
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions base actual Crypto.BlsFpFromBytes.StandardRISCV64.rejectProgram events out ∧
      Crypto.BlsFpFromBytes.StandardRISCV64.rejection c.cpu = view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base c.cpu) out ∧
      (∀ p, ¬(Crypto.BlsFpFromBytes.StandardRISCV64.scope base c.cpu).exclusive p → out.mem.cells p = actual.mem.cells p) := by
  obtain ⟨events, path⟩ := Crypto.BlsFpFromBytes.StandardRISCV64.reject_replay c bad
  obtain ⟨out, lifted, same, frame⟩ := poly_restore_replay path actual seen
  exact ⟨events, out, lifted, same, frame⟩

theorem standard_parser_accept_restore {base : Addr} {actual : CPU}
    (c : Crypto.BlsFpFromBytes.StandardRISCV64.Invocation base) {a b d : List (List Access)} (path : Crypto.BlsFpFromBytes.StandardRISCV64.Path c a b d)
    (seen : c.cpu = view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base c.cpu) actual) :
    ∃ first second out,
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions base actual Crypto.BlsFpFromBytes.StandardRISCV64.transfer a first ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpMul.Standard.riscvInstructions (Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase base) first
        Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode b second ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions base second (Crypto.BlsFpFromBytes.StandardRISCV64.tail 0) d out ∧
      Crypto.BlsFpFromBytes.StandardRISCV64.finished c.cpu = view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base c.cpu) out ∧
      (∀ p, ¬(Crypto.BlsFpFromBytes.StandardRISCV64.scope base c.cpu).exclusive p → out.mem.cells p = actual.mem.cells p) := by
  obtain ⟨first, ps, hs, fs⟩ := poly_restore_replay path.wrapper actual seen
  obtain ⟨second, pt, ht, ft⟩ := poly_restore_replay path.inner first hs
  obtain ⟨out, pu, hu, fu⟩ := poly_restore_replay path.tail second ht
  exact ⟨first, second, out, ps, pt, pu, hu, fun p hp => (fu p hp).trans ((ft p hp).trans (fs p hp))⟩

end Crypto.BlsG1Uncompress.RISCV64
