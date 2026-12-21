import Proofs.KzgVerifyCellKzgProofBatch.X86ProofDone
import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayPath

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput)
open Entrance.Rows (Counter Path)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

structure Start (c : Context) (l : Layout) (v : Input) (t : Cpu) (xs : List Event) (s : Cpu) : Prop where
  path : ScreenPath c v t xs s
  state : Arrays.Initial c l v t s

structure Keys (c : Context) (l : Layout) (v : Input) (t : Cpu) (xs : List Event)
    (j : Commitments.Journal) (p : Prefix) (s : Cpu) : Prop where
  ran : ∃ first, Start c l v t xs first ∧ Commitments.Loop c l v t first j (some p) s

structure ParsedCells (c : Context) (l : Layout) (v : Input) (t : Cpu) (xs : List Event)
    (j : Commitments.Journal) (p : Prefix) (reset : List Event) (log : Cells.Log)
    (ys : List CosetEvals) (s : Cpu) : Prop where
  ran : ∃ keys, Keys c l v t xs j p keys ∧ Path c keys reset (Cells.beginCells keys) ∧
    Cells.Run c l v t p (Cells.beginCells keys) log (some ys) s

variable {xs reset : List Event} {j : Commitments.Journal} {log : Cells.Log}

theorem Keys.completed (h : Keys c l v t xs j p s) : Commitments.Completed c l v t p s := by
  obtain ⟨_,_,run⟩ := h.ran
  exact run.success.1

theorem ParsedCells.completed (h : ParsedCells c l v t xs j p reset log ys s) :
    Cells.Completed c l v t p ys s := by
  obtain ⟨_,_,_,run⟩ := h.ran
  exact (Cells.success run).1

structure Resources (c : Context) (l : Layout) (v : Input) (t : Cpu) : Prop where
  screen : Blocks.ArrayAccess c l v t
  search : ∀ {xs s}, Start c l v t xs s → Commitments.Rights c l v (stack t)
  commitments : ∀ {xs s}, Start c l v t xs s → Commitments.Supply c l v t s
  cellReset : ∀ {xs j p s}, Keys c l v t xs j p s → Native.Rights c.auth s Rows.reset
  cellsPC : canonical (c.base + 574#64) = true
  cellsEnd : canonical (c.base + 631#64) = true
  cellTest : Rows.TestAllowed c (stack t) .cells
  proofReset : ∀ {xs j p reset log ys s}, ParsedCells c l v t xs j p reset log ys s →
    Native.Rights c.auth s Rows.reset
  proofsPC : canonical (c.base + 640#64) = true
  proofsEnd : canonical (c.base + 693#64) = true
  proofTest : Rows.TestAllowed c (stack t) .proofs
  cells : ∀ {xs j p s}, Keys c l v t xs j p s → Cells.Supply c l v t p (Cells.beginCells s)
  proofs : ∀ {xs j p reset log ys s}, ParsedCells c l v t xs j p reset log ys s →
    Proofs.Supply c l v t p ys (Proofs.beginProofs s)

theorem Start.active (h : Start c l v t xs s) (a : Resources c l v t) :
    Commitments.Active c l v t .empty s :=
  ⟨(a.search h).first a.screen.entry h.state,a.search h⟩

theorem Keys.restart (h : Keys c l v t xs j p s) (a : Resources c l v t) :
    Counter.At c (.restart false) s :=
  h.completed.restart a.cellsPC (a.cellReset h)

theorem Keys.first (h : Keys c l v t xs j p s) (a : Resources c l v t) :
    Cells.Here c l v t p [] (Cells.beginCells s) :=
  Cells.Here.first h.completed (h.restart a) a.cellsEnd a.cellTest

theorem ParsedCells.restart (h : ParsedCells c l v t xs j p reset log ys s)
    (a : Resources c l v t) : Counter.At c (.restart true) s :=
  h.completed.restart a.proofsPC (a.proofReset h)

theorem ParsedCells.first (h : ParsedCells c l v t xs j p reset log ys s)
    (a : Resources c l v t) : Proofs.Here c l v t p ys [] (Proofs.beginProofs s) :=
  Proofs.Here.first h.completed (h.restart a) a.proofsEnd a.proofTest

#print axioms Start.active
#print axioms Keys.first
#print axioms ParsedCells.first
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
