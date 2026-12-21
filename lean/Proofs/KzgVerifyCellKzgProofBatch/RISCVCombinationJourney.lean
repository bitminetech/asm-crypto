import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationPermit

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

open Powers (Execution)
open Combination (Permit Combined)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events instructionBound)
open Crypto.BlsMillerLoop (Unchanged)

structure Plan (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  drive : Drive j
  held : j.Held (Columns.area l v 3)
  access : ∀ {xs log out powers m}, Segment j xs log out →
    Execution c l v u p (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.challenge v p ys ps) out.1 powers m →
    Nonempty (Permit c rom l v a u m)

structure Journey (j : Delivery image h outer) (rom : Rom) (a : Values)
    (xs log powers front body : Events) (t : CPU) where
  out : CPU × Crypto.RISCV64.SailPort.Machine
  middle : CPU
  segment : Segment j xs log out
  count : xs.length = 28
  run : Execution c l v u p (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.challenge v p ys ps) out.1 powers middle
  result : Combined c rom l v a u middle front body t

variable {rom : Rom} {a : Values} {powers front body : Events} {t : CPU}

theorem Journey.bound (r : Journey j rom a xs log powers front body t) :
    (xs ++ log ++ powers ++ front ++ body).length ≤
      28 + j.budget + Powers.budget v.commitments.size +
      Combination.steps .proofs + instructionBound v.commitments.size := by
  have limit : body.length ≤ instructionBound v.commitments.size := r.result.body.bound
  simp only [List.length_append,r.count,r.run.steps,r.result.cost]
  have := r.segment.bound
  omega

theorem Journey.output (r : Journey j rom a xs log powers front body t) :
    t.pc = c.base + 648#64 ∧ t.reg 10 = 0 ∧
    G1Fft.HasPoint t.mem (Linear.output .proofs l v) (a.term v .proofs) :=
  ⟨(r.result.site.returned r.result.body).1,r.result.body.success,r.result.body.value⟩

theorem Journey.column (r : Journey j rom a xs log powers front body t)
    (i : Nat) (lt : i < 5) (held : j.Held (Columns.area l v i)) :
    Unchanged s.mem t.mem (Columns.area l v i) := by
  have first := r.segment.retained r.run i lt held
  have second := r.result.frame.column h.path.done.state.table.room r.result.body i (by omega)
  exact fun q hit => (second q hit).trans (first q hit)

theorem Journey.scalars (r : Journey j rom a xs log powers front body t) :
    Unchanged r.middle.mem t.mem (Columns.area l v 5) :=
  r.result.frame.column h.path.done.state.table.room r.result.body 5 (by decide)

theorem Plan.paired {w : CPU} {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : Plan j rom a) (e : Plan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs log powers front body m n, Nonempty (Journey j rom a xs log powers front body m) ∧
      Nonempty (Journey right rom a xs log powers front body n) := by
  obtain ⟨xs,log,y,z,powers,m,n,left,right',len,first,second⟩ := d.drive.paired e.drive same
  obtain ⟨one⟩ := d.access left first
  obtain ⟨two⟩ := e.access right' second
  obtain ⟨front,body,r,b,⟨run⟩,⟨otherRun⟩⟩ :=
    one.pair two first.done second.done ok same
      (left.inputs first d.held ok) (right'.inputs second e.held ok)
  exact ⟨xs,log,powers,front,body,r,b,⟨⟨y,m,left,len,first,run⟩⟩,⟨⟨z,n,right',len,second,otherRun⟩⟩⟩

#print axioms Journey.bound
#print axioms Journey.output
#print axioms Journey.column
#print axioms Journey.scalars
#print axioms Plan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
