import Proofs.BlsG1InSubgroup.RISCVScope

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

/-- Carry linked code and the complete Sail fetch window across one child call.
    The byte agreement also covers the two bytes allowed for a final compressed
    instruction fetch. -/
theorem code_after_child {P : Addr → Prop} {env : MemorySchedule P}
    {chunks : List (Array UInt8)} {base : Addr} {before after : CPU}
    (entry : ScheduledCode env chunks base before)
    (frame : ∀ j < byteLength chunks + 2,
      after.mem.cells (base + BitVec.ofNat 64 j) = before.mem.cells (base + BitVec.ofNat 64 j)) :
    ScheduledCode env chunks base after := by
  refine ⟨?_, ⟨entry.place.window, ?_, entry.place.packed⟩, entry.held, entry.executable⟩
  · intro j hj
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (frame j (by omega)))).trans (entry.image j hj)
  · exact (canExec_cells_eq _ _ _ _ frame).trans entry.place.executable

#print axioms code_after_child

end Crypto.BlsG1InSubgroup.RISCV64
