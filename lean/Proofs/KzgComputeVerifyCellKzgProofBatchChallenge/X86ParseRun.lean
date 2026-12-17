import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ParseEntry
import Proofs.KzgComputeChallenge.X86Nested
import Proofs.KzgComputeCells.X86DecodePair
import Proofs.BlsKeyValidatePoint.X86Parser

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.ParseEntry

open Crypto.X86_64 (byteView)
open Crypto.Baseline (Address Region Authority AccessEvent EnvironmentAccess CallAccess)
open Crypto.Kzg.BlobToPoly.X86_64
open Crypto.Kzg.ComputeChallenge.X86_64 (nested nested_holds restrict_event)
open Crypto.Kzg.ComputeCells.X86_64 (linked_keeps)

variable {b : Buffers} {q : Request} {i : Fin q.cells.size} {stack : Region}
    {fixed : Region → Prop} {base : Address} {auth : Authority} {s : X86.Cpu}
    (h : ParseEntry b q i stack fixed base auth s)
    (space : Allocation b q stack fixed) (env : Crypto.X86_64.Environment (ownership b stack fixed)) (tick : Nat)

def child : (h.parser space).Environment :=
  nested env tick h.grants

structure Run (events : List Crypto.X86_64.Event) (out : X86.Cpu) : Prop where
  path : Crypto.X86_64.Linked.LinkedSchedule (family base) auth (h.child space env tick) 0 s events out
  result : Result (h.parser space).borrowed out
  bound : events.length ≤ 512 * 64 + 22
  status : out.regs.get .rax = BlobToPoly.status (fields q.cells[i.val])
  accepted : out.regs.get .rax = 0 ↔ q.cellOK i
  allowed : ∀ e ∈ events, CallAccess (ownership b stack fixed) (Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2)
  stable : b.Stable q (byteView s.mem) (byteView out.mem)
  keeps : ∀ p, (ownership b stack fixed).protected p → ¬(scope base s 64).exclusive p →
    out.mem.read p = s.mem.read p

theorem adapt {events : List Crypto.X86_64.Event} {stop : X86.Cpu}
    (run : SerialResult (h.parser space).borrowed stop events) :
    ∃ out, Run h space env tick events out := by
  obtain ⟨out,path,bound,result,access⟩ := decode_schedule (h.parser space) (h.child space env tick) run
  have kept : ∀ p, (ownership b stack fixed).protected p → ¬(scope base s 64).exclusive p →
      out.mem.read p = s.mem.read p := by
    intro p hit away
    apply linked_keeps path (nested_holds env tick h.grants hit)
    exact fun e he w => away ((access e he).2.1 p w)
  have values := cell_result (h.parser space).borrowed i rfl h.raw h.input result
  refine ⟨out,path,result,bound,values.1,values.2.1,?_,?_,kept⟩
  · exact fun e he => h.grants.widen (access e he)
  · apply space.stable h.frame (h.ready.temporary (.inr rfl)) _ h.ready
    intro p hit away
    rw [← h.output_eq] at away
    exact Crypto.BlsKeyValidatePoint.X86_64.byteView_cells (kept p hit away)

#print axioms adapt
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.ParseEntry
