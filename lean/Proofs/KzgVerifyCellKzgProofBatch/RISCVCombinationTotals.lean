import Proofs.KzgVerifyCellKzgProofBatch.TotalSource
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationKeys

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List (List Crypto.RISCV64.Access)} {out : (CPU × Crypto.RISCV64.SailPort.Machine)}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : CPU}

open Combination (CommitmentPermit CommitmentsCombined)

structure Accumulated (j : Delivery image h outer) (rom : Rom) (a : Values)
    (xs log powers front body zero totals : Events) (m : CPU) where
  prior : CPU
  first : CPU
  journey : Journey j rom a xs log powers front body prior
  clear : Clear.Execution c l v p a u prior zero first
  loop : Sum.Loop c l v p a u first totals m

variable {m n : CPU} {totals setup callLog : Events}

theorem Accumulated.column (r : Accumulated j rom a xs log powers front body zero totals m)
    (i : Nat) (lt : i < 5) (held : j.Held (Columns.area l v i)) :
    Unchanged s.mem m.mem (Columns.area l v i) := by
  have room := r.loop.done.bank.room
  intro q hit
  refine (r.loop.outside q ?_ ?_).trans (r.journey.retained r.clear i lt held q hit)
  · exact fun bad => room.space.scratch q ⟨bad,
      (Columns.usable room.space.valid room.ready i (by omega)).inside q hit⟩
  · exact fun bad => Columns.separate room.space.valid room.ready (show i < 6 by omega)
      (by decide) q ⟨hit,bad⟩

theorem Accumulated.inputs (r : Accumulated j rom a xs log powers front body zero totals m)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (held : j.Held (Columns.area l v 2)) :
    Linear.Data .commitments l v a m.mem :=
  Linear.commitmentInputs r.loop.done.bank.room ok h.path.done.data.cells.points
    (r.column 2 (by decide) held) r.loop.done.totals

structure Continue (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  init : Plan j rom a
  held : ∀ i < 3, j.Held (Columns.area l v i)
  clear : ∀ {xs log powers front body t}, Journey j rom a xs log powers front body t →
    Clear.Access c (Totals.area l v).base p.keys.size t
  sum : ∀ {xs log powers front body t zero first}, Journey j rom a xs log powers front body t →
    Clear.Execution c l v p a u t zero first → Sum.Supply c l v p a u first
  permit : ∀ {xs log powers front body zero totals m},
    Accumulated j rom a xs log powers front body zero totals m →
    Nonempty (CommitmentPermit c rom l v a u m)

theorem Continue.accumulate {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : Continue j rom a) (e : Continue right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body zero totals m n,
      Nonempty (Accumulated j rom a xs log powers front body zero totals m) ∧
      Nonempty (Accumulated right rom a xs log powers front body zero totals n) := by
  obtain ⟨xs,log,powers,front,body,u',w',⟨left⟩,⟨otherRun⟩⟩ := d.init.paired e.init ok same
  have first := left.ready ok (d.clear left)
  have second := otherRun.ready ok (e.clear otherRun)
  obtain ⟨zero,b,k,clearL,clearR⟩ := first.paired second same
  have src := left.source ok (d.held 0 (by decide)) (d.held 1 (by decide)) clearL
  have src' := otherRun.source ok (e.held 0 (by decide)) (e.held 1 (by decide)) clearR
  obtain ⟨totals,m,n,runL,runR,_⟩ := (d.sum left clearL).paired (e.sum otherRun clearR) same
    (Sum.start clearL.done src) (Sum.start clearR.done src')
  exact ⟨xs,log,powers,front,body,zero,totals,m,n,⟨⟨u',b,left,clearL,runL⟩⟩,
    ⟨⟨w',k,otherRun,clearR,runR⟩⟩⟩

#print axioms Accumulated.column
#print axioms Accumulated.inputs
#print axioms Continue.accumulate
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
