import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVParseEntry
import Proofs.KzgComputeChallenge.RISCVNested
import Proofs.KzgComputeCells.RISCVDecodePair


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.ParseEntry

open Crypto.Baseline (Address Region Authority AccessEvent EnvironmentAccess CallAccess)
open Crypto.Kzg.BlobToPoly.RISCV64
open Crypto.Kzg.ComputeChallenge.RISCV64 (nested nested_holds restrict_event)
open Crypto.Kzg.ComputeCells.RISCV64 (sail_keeps)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)

variable {b : Buffers} {q : Request} {i : Fin q.cells.size} {stack : Region}
    {fixed : Region → Prop} {base : Address} {s : Crypto.RISCV64.CPU}
    (h : ParseEntry b q i stack fixed base s)
    (space : Allocation b q stack fixed) (env : Crypto.RISCV64.MemorySchedule (ownership b stack fixed).protected) (tick : Nat)


structure Context (b : Buffers) (stack : Region) (fixed : Region → Prop) (s : Crypto.RISCV64.CPU) where
  event : Nat → Crypto.RISCV64.CPU → AccessEvent
  permitted : ∀ i u, EnvironmentAccess (ownership b stack fixed) (event i u)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine s
  ram : ∀ p, (ownership b stack fixed).protected p → RAMWindow p 1

variable (ctx : Context b stack fixed s)

def child : (h.parser space).Environment where
  schedule := nested env tick h.grants
  event i := ctx.event (tick + i)
  permitted i t := restrict_event h.grants (ctx.permitted (tick + i) t)
  machine := ctx.machine
  board := ctx.board
  initial := ctx.initial
  placement := h.image.placement
  executable tag i u before := by
    apply (canExec_cells_eq _ _ _ _ (fun j fits => ?_)).trans before
    exact (env.preserves (tick + i) u _ (.inl (.inr
      ⟨_,h.code tag,caller_region_contains_offset _ (space.constantsValid _ (h.code tag)) j fits⟩))).symm
  ram p hit := ctx.ram p (h.grants.protects p hit)

structure Run (events : List (List Crypto.RISCV64.Access)) (out : Crypto.RISCV64.CPU) (last : Machine) : Prop where
  path : SailExecution (h.parser space) (h.child space env tick ctx) events (out,last)
  result : Result (h.parser space) out
  bound : events.length ≤ 2048 * 64 + 36
  status : out.reg 10#5 = BlobToPoly.status (fields q.cells[i.val])
  accepted : out.reg 10#5 = 0 ↔ q.cellOK i
  allowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess (ownership b stack fixed) (Crypto.RISCV64.memoryEvent a)
  stable : b.Stable q s.mem out.mem
  keeps : ∀ p, (ownership b stack fixed).protected p → ¬(scope base s 64).exclusive p →
    out.mem.cells p = s.mem.cells p

theorem adapt {events : List (List Crypto.RISCV64.Access)} {stop : Crypto.RISCV64.CPU}
    (run : SerialResult (h.parser space).borrowed stop events) :
    ∃ out last, Run h space env tick ctx events out last := by
  obtain ⟨out,path,bound,result,access⟩ := decode_schedule (h.parser space) (h.child space env tick ctx) run
  have kept : ∀ p, (ownership b stack fixed).protected p → ¬(scope base s 64).exclusive p →
      out.1.mem.cells p = s.mem.cells p := by
    intro p hit away
    apply sail_keeps path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
      (nested_holds env tick h.grants hit)
    exact fun e he a ha w => away ((access e he a ha).2.1 p w)
  have values := cell_result (h.parser space) i rfl h.raw h.input result
  refine ⟨out.1,out.2,path,result,bound,values.1,values.2.1,?_,?_,kept⟩
  · exact fun e he a ha => h.grants.widen (access e he a ha)
  · apply space.stable h.frame (h.ready.temporary (.inr rfl)) _ h.ready
    intro p hit away
    rw [← h.output_eq] at away
    exact (kept p hit away)

#print axioms adapt
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.ParseEntry
