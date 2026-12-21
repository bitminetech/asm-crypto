import Proofs.KzgVerifyCellKzgProofBatch.ARMProofDone
import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayPath

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

structure Start (c : Context) (l : Layout) (v : Input) (t : State) (xs : List InstructionObservation) (s : State) : Prop where
  path : ScreenPath c v t xs s
  state : Arrays.Initial c l v t s

structure Keys (c : Context) (l : Layout) (v : Input) (t : State) (xs : List InstructionObservation)
    (j : Commitments.Journal) (p : Prefix) (s : State) : Prop where
  ran : ∃ first, Start c l v t xs first ∧ Commitments.Loop c l v t first j (some p) s

structure ParsedCells (c : Context) (l : Layout) (v : Input) (t : State) (xs : List InstructionObservation)
    (j : Commitments.Journal) (p : Prefix) (reset : List InstructionObservation) (log : Cells.Log)
    (ys : List CosetEvals) (s : State) : Prop where
  ran : ∃ keys, Keys c l v t xs j p keys ∧ Path c keys reset (Cells.beginCells keys) ∧
    Cells.Run c l v t p (Cells.beginCells keys) log (some ys) s

variable {xs reset : List InstructionObservation} {j : Commitments.Journal} {log : Cells.Log}

theorem Keys.completed (h : Keys c l v t xs j p s) : Commitments.Completed c l v t p s := by
  obtain ⟨_,_,run⟩ := h.ran
  exact run.success.1

theorem ParsedCells.completed (h : ParsedCells c l v t xs j p reset log ys s) :
    Cells.Completed c l v t p ys s := by
  obtain ⟨_,_,_,run⟩ := h.ran
  exact (Cells.success run).1

structure Resources (c : Context) (l : Layout) (v : Input) (t : State) : Prop where
  screen : Blocks.ArrayAccess c l v t
  search : ∀ {xs s}, Start c l v t xs s → Search.Permissions l v (stack t) s.mem
  commitments : ∀ {xs s}, Start c l v t xs s → Commitments.Supply c l v t s
  cells : ∀ {xs j p s}, Keys c l v t xs j p s → Cells.Supply c l v t p (Cells.beginCells s)
  proofs : ∀ {xs j p reset log ys s}, ParsedCells c l v t xs j p reset log ys s →
    Proofs.Supply c l v t p ys (Proofs.beginProofs s)

theorem Start.active (h : Start c l v t xs s) (a : Resources c l v t) :
    Commitments.Active c l v t .empty s :=
  ⟨Commitments.Here.initial h.state a.screen.entry,a.search h⟩

theorem Keys.restart (h : Keys c l v t xs j p s) :
    Counter.At c (.restart false) s :=
  h.completed.restart

theorem Keys.first (h : Keys c l v t xs j p s) :
    Cells.Here c l v t p [] (Cells.beginCells s) :=
  Cells.Here.first h.completed h.restart

theorem ParsedCells.restart (h : ParsedCells c l v t xs j p reset log ys s)
    : Counter.At c (.restart true) s :=
  h.completed.restart

theorem ParsedCells.first (h : ParsedCells c l v t xs j p reset log ys s)
    : Proofs.Here c l v t p ys [] (Proofs.beginProofs s) :=
  Proofs.Here.first h.completed h.restart

#print axioms Start.active
#print axioms Keys.first
#print axioms ParsedCells.first
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
