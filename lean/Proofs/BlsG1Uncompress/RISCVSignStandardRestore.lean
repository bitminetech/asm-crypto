import Proofs.BlsG1Uncompress.RISCVLinkedReplay
import Proofs.BlsFpSignBit.RISCVStandardTrace
import Proofs.BlsFp6Mul.RISCVPolyViewReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view poly_restore_replay)
open Crypto.BlsFpSignBit.RISCV64.StandardCall

theorem sign_standard_restore {base callerBase : Addr} {actual : CPU}
    {children : List (List (Array UInt8) × Addr)}
    (c : Crypto.BlsFpSignBit.RISCV64.StandardCall.Invocation base) {a b d e f : List (List Access)}
    (path : Crypto.BlsFpSignBit.RISCV64.StandardCall.Path c a b d e f)
    (seen : c.cpu = view (scope base c.cpu) actual)
    (signMember : (Crypto.BlsFpSignBit.Standard.riscvInstructions, base) ∈ children)
    (canonicalMember : (Crypto.BlsFpCanonical.Standard.riscvInstructions, canonicalBase base) ∈ children)
    (mulMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase (canonicalBase base)) ∈ children) :
    ∃ out,
      LinkedReplay callerBase children actual (a ++ b ++ d ++ e ++ f) out ∧
      finished c = view (scope base c.cpu) out ∧
      (∀ p, ¬(scope base c.cpu).exclusive p → out.mem.cells p = actual.mem.cells p) := by
  obtain ⟨u, one, viewOne, frameOne⟩ := poly_restore_replay path.start actual seen
  obtain ⟨v, two, viewTwo, frameTwo⟩ := poly_restore_replay path.child.wrapper u viewOne
  obtain ⟨w, three, viewThree, frameThree⟩ := poly_restore_replay path.child.inner v viewTwo
  obtain ⟨x, four, viewFour, frameFour⟩ := poly_restore_replay path.child.tail w viewThree
  obtain ⟨out, five, viewFive, frameFive⟩ := poly_restore_replay path.exit x viewFour
  refine ⟨out, ?_, viewFive, ?_⟩
  · simpa only [List.append_assoc] using
      ((((child_linked signMember one).append (child_linked canonicalMember two)).append
        (child_linked mulMember three)).append (child_linked canonicalMember four)).append (child_linked signMember five)
  · intro p outside
    exact (frameFive p outside).trans ((frameFour p outside).trans ((frameThree p outside).trans
      ((frameTwo p outside).trans (frameOne p outside))))

end Crypto.BlsG1Uncompress.RISCV64
