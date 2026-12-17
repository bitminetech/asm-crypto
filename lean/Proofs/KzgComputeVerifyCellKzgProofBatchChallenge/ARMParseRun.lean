import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMParseEntry
import Proofs.KzgComputeChallenge.ARMNested
import Proofs.KzgComputeCells.ARMDecodePair


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.ParseEntry

open Crypto.Baseline (Address Region Authority AccessEvent EnvironmentAccess CallAccess)
open Crypto.Kzg.BlobToPoly.ARM64
open Crypto.Kzg.ComputeChallenge.ARM64 (nested nested_holds restrict_event)
open Crypto.Kzg.ComputeCells.ARM64 (linked_keeps)

variable {b : Buffers} {q : Request} {i : Fin q.cells.size} {stack : Region}
    {fixed : Region → Prop} {base : Address} {s : Arm64.State}
    (h : ParseEntry b q i stack fixed base s)
    (space : Allocation b q stack fixed) (env : Crypto.ARM64.Imported.BorrowEnvironment (ownership b stack fixed) (fun _ => True)) (tick : Nat)

def child : (h.parser space).Environment :=
  nested env tick h.grants

structure Run (events : List Crypto.ARM64.Imported.InstructionObservation) (out : Arm64.State) : Prop where
  path : Crypto.ARM64.Linked.LinkedSchedule (imageAt base) (h.child space env tick) 0 s events out
  result : Result (h.parser space) out
  bound : events.length ≤ 276 * 64 + 21
  status : out.readReg64 .x0 = BlobToPoly.status (fields q.cells[i.val])
  accepted : out.readReg64 .x0 = 0 ↔ q.cellOK i
  allowed : ∀ e ∈ events, CallAccess (ownership b stack fixed) (Crypto.ARM64.Imported.observedAccessEvent e)
  stable : b.Stable q s.mem out.mem
  keeps : ∀ p, (ownership b stack fixed).protected p → ¬(scope base s 64).exclusive p →
    out.mem.cells p = s.mem.cells p

theorem adapt {events : List Crypto.ARM64.Imported.InstructionObservation} {stop : Arm64.State}
    (run : SerialResult (h.parser space).borrowed stop events) :
    ∃ out, Run h space env tick events out := by
  obtain ⟨out,path,bound,result,access⟩ := decode_schedule (h.parser space) (h.child space env tick) run
  have kept : ∀ p, (ownership b stack fixed).protected p → ¬(scope base s 64).exclusive p →
      out.mem.cells p = s.mem.cells p := by
    intro p hit away
    apply linked_keeps path (nested_holds env tick h.grants hit)
    exact fun e he w => away ((access e he).2.1 p w)
  have values := cell_result (h.parser space) i rfl h.raw h.input result
  refine ⟨out,path,result,bound,values.1,values.2.1,?_,?_,kept⟩
  · exact fun e he => h.grants.widen (access e he)
  · apply space.stable h.frame (h.ready.temporary (.inr rfl)) _ h.ready
    intro p hit away
    rw [← h.output_eq] at away
    exact (kept p hit away)

#print axioms adapt
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.ParseEntry
