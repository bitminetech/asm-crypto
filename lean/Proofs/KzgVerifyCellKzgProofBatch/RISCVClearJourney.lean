import Proofs.KzgVerifyCellKzgProofBatch.TotalSource
import Proofs.KzgVerifyCellKzgProofBatch.RISCVClearRun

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

theorem Journey.ready (r : Journey j rom a xs log powers front body t)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (grant : Clear.Access c (Totals.area l v).base p.keys.size t) :
    Clear.Plan c l v p a u t :=
  Clear.plan r.run.done r.result (Totals.batch ok) grant

theorem Journey.retained (r : Journey j rom a xs log powers front body t)
    (done : Clear.Execution c l v p a u t zero w) (i : Nat) (lt : i < 5)
    (held : j.Held (Columns.area l v i)) :
    Unchanged s.mem w.mem (Columns.area l v i) :=
  fun q hit => (done.prior i (by omega) q hit).trans (r.column i lt held q hit)

theorem Journey.source (r : Journey j rom a xs log powers front body t)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (ptr : j.Held (Columns.area l v 0)) (idx : j.Held (Columns.area l v 1))
    (done : Clear.Execution c l v p a u t zero w) :
    Totals.Source l v p a w.mem := by
  have room := done.done.bank.room
  have table := h.path.done.state.table.stored.keep room
    (r.retained done 0 (by decide) ptr) (r.retained done 1 (by decide) idx)
  exact Totals.source room ok table r.run.done.data
    (fun q hit => (done.prior 5 (by decide) q hit).trans (r.scalars q hit))
    r.output.2.2 (Totals.outside room done.outside)

#print axioms Journey.ready
#print axioms Journey.retained
#print axioms Journey.source
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
