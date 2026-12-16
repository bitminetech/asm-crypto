import Proofs.KzgEvalToCoeff.RISCVRestoration
import Proofs.KzgEvalToCoeff.Reference
import Proofs.KzgDomain.Qualified.ARMValue

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

namespace Crypto.Kzg.EvalToCoeff.RISCV64
open Crypto.KzgBitReversal (Index address entries reversed address_in_arena)
open Crypto.Kzg.Domain.Qualified.ARM64 (permutation_pointwise)
open Crypto.ARM64.Imported (InstructionObservation read8_of_cell projection_read64)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.RISCV64.SailPort (Machine)
section
variable {base : Addr} {s start mid entry swapped out : CPU} {c : Invocation base s} {env : Environment base s}
  {firstEvents rootEvents callEvents bitEvents finishEvents : List (List Access)} {m mRoot mCall mBit mFinish : Machine}
  (first : FirstCall c env firstEvents m start) (root : RootsRun c env firstEvents m start rootEvents mRoot mid)
  (second : SecondCall (mid := mid) c env (firstEvents.length + rootEvents.length) mRoot callEvents mCall entry)
  (bit : ReversalRun first root second bitEvents mBit swapped)

include first root second bit in
theorem data_ready : Fft.Reversed (poly s) s.mem swapped.mem 12 ∧
    Prefix swapped.mem (table s).base 4096 4096 := by
  constructor
  case right =>
    have h := root.result.value
    rw [root_entry_destination] at h
    apply prefix_cells c.tableValid h
    intro p hit
    have held : (scope base s).protected p := .inr (.inr (.inl hit))
    exact (bit.kept p held (fun q => c.tablePoly p ⟨hit,q⟩)).trans (second.cell_eq root p held)
  funext i j
  let q := address (s.reg 10#5) (reversed 12 i) j
  have qPoly : (poly s).Contains q := address_in_arena (base := s.reg 10#5) (bits := 12) (stride := 32)
    c.polyValid (reversed 12 i) j
  have actual := permutation_pointwise bit.result.values i j
  change swapped.mem.read8 (address (entry.reg 10#5) i j) =
    entry.mem.read8 (address (entry.reg 10#5) (reversed 12 i) j) at actual
  rw [second.reverse_dest root] at actual
  exact actual.trans (read8_of_cell q (second.poly_cell first root q qPoly))

end
end Crypto.Kzg.EvalToCoeff.RISCV64
