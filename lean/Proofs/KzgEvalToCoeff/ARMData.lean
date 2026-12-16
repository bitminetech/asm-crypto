import Proofs.KzgEvalToCoeff.ARMRestoration
import Proofs.KzgEvalToCoeff.Reference
import Proofs.KzgDomain.Qualified.ARMValue

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

namespace Crypto.Kzg.EvalToCoeff.ARM64
open Crypto.KzgBitReversal (Index address entries reversed address_in_arena)
open Crypto.Kzg.Domain.Qualified.ARM64 (permutation_pointwise)
open Crypto.ARM64.Imported (InstructionObservation read8_of_cell projection_read64)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Arm64 (State)
theorem data_ready {base : Word} {s start mid actual reversedState : State}
    {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {rootEvents wrapperEvents reverseEvents : List InstructionObservation}
    {wrapper : ReversalWrapper (mid := mid) c env (tick + rootEvents.length) wrapperEvents actual}
    {fpcr : BitVec 32}
    (roots : RootsRun (start := start) c env tick rootEvents mid)
    (reverse : ReversalRun wrapper fpcr reverseEvents reversedState)
    : Fft.Reversed (poly s) s.mem reversedState.mem 12 ∧
      Prefix reversedState.mem (table s).base 4096 4096 := by
  constructor
  case right =>
    apply prefix_cells c.tableValid roots.tablePrefix
    exact fun p hit => reverse.kept p (.inr (.inr (.inl hit))) (fun q => c.tablePoly p ⟨hit,q⟩)
  funext i j
  change reversedState.mem.read8 (address (s.readReg64 .x0) i j) =
    s.mem.read8 (address (s.readReg64 .x0) (reversed 12 i) j)
  let a := reverse.admission
  have arg : actual.readReg64 .x0 = s.readReg64 .x0 := by
    have proj : actual.readReg64 .x0 = (reversalEntry base mid).readReg64 .x0 := by
      simpa only [projection_read64] using (congrArg (·.readReg64 .x0) wrapper.cpu).symm
    exact proj.trans ((reversal_entry_registers roots.pc).2.2.1.trans
      ((roots.saved ⟨2, by decide⟩).trans (roots_entry_registers base s).2.2.2.2.1))
  have pointer := (congrArg (·.readReg64 .x0) a.cpu).trans arg
  have transport (bits width : Nat) (before after : State) (p : Word)
      (hbits : bits = 12) (hwidth : width = 32)
      (result : Array.ofFn (entries (bits := bits) (stride := width) p after.mem.read8) =
        EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation
          (Array.ofFn (entries (bits := bits) (stride := width) p before.mem.read8))) :
      Array.ofFn (entries (bits := 12) (stride := 32) p after.mem.read8) =
        EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation
          (Array.ofFn (entries (bits := 12) (stride := 32) p before.mem.read8)) := by
    subst bits width
    exact result
  have typed := transport a.call.bits a.call.stride a.call.cpu reversedState _
    a.bits a.stride reverse.result.result
  rw [pointer, a.cpu] at typed
  have word := permutation_pointwise typed i j
  have hit : (poly s).Contains (address (s.readReg64 .x0) (reversed 12 i) j) :=
    address_in_arena (base := s.readReg64 .x0) (bits := 12) (stride := 32) c.polyValid _ _
  exact word.trans (read8_of_cell _ ((wrapper.cells _ (.inr (.inr (.inr hit)))).symm.trans (roots.poly_cells hit)))

end Crypto.Kzg.EvalToCoeff.ARM64
