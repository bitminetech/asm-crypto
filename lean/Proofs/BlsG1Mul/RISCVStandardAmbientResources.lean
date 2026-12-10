import Proofs.BlsG1Mul.RISCVStandardAmbientChildEntry
import Proofs.BlsG1Mul.RISCVStandardEntryPair

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_register)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem clipped_resources (s : CPU) (r : EntryResources s) :
    EntryResources (view (scopeAt s) s) := by
  refine ⟨clipped_code s r.loaded, clipped_grants s r.grants, clipped_stack s r.stack,
    ?_, ?_, clipped_inputs s r.inputs, clipped_literal s r.literal, ?_, clipped_child s r.loaded r.grants r.child⟩
  · simpa only [view_register] using r.stackAligned
  · simpa only [view_register] using r.linkAligned
  · simpa only [view_pc] using clipped_output s r.output

#print axioms clipped_resources
end Crypto.BlsG1Mul.Standard.RISCV64
