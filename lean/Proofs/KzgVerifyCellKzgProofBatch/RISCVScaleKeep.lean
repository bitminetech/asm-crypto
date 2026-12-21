import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleTerms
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

open Crypto.Kzg.G1Lincomb.RISCV64 (instructionBound)

variable {totals setup callLog domain : Events} {z : CPU}

variable {shifts reset rows args resultLog weights layout final : Events}
variable (r : Terms j rom a xs log powers front body zero totals setup callLog domain shifts reset rows args resultLog weights layout final t)
include r

theorem Terms.pointFrame (k : Linear) (old : k.result + 144 ≤ Linear.scaled.result) :
    Unchanged r.middle.mem t.mem (Linear.output k l v) := by
  have room := r.bank.room
  have valid := Linear.output_info k room
  have sep : (Linear.output k l v).Disjoint (Linear.output .scaled l v) := by
    have space := room.space.valid.workspace room.ready.space
    apply space.separate
    all_goals have := space.space; simp only [Linear.result] at *; omega
  intro q hit
  exact r.result.frame.kept room r.result.body q
    (fun bad => room.space.scratch q ⟨bad,valid.inside q hit⟩)
    (fun bad => Linear.pool_result k room.space.valid room.ready q ⟨hit,bad⟩)
    (fun bad => sep q ⟨hit,bad⟩)

theorem Terms.points (k : Linear) :
    G1Fft.HasPoint t.mem (k.output l v) (a.term v k) := by
  have room := r.bank.room
  cases k with
  | proofs => exact r.previous.points.1.move (G1Fft.same_point (Linear.output_info .proofs room).valid
      rfl (r.pointFrame .proofs (by decide)))
  | commitments => exact r.previous.points.2.1.move (G1Fft.same_point (Linear.output_info .commitments room).valid
      rfl (r.pointFrame .commitments (by decide)))
  | interpolant => exact r.previous.points.2.2.move (G1Fft.same_point (Linear.output_info .interpolant room).valid
      rfl (r.pointFrame .interpolant (by decide)))
  | scaled => exact r.output.2.2

theorem Terms.key (ptr : s.reg 9 = l.settings) : t.reg 9 = l.settings := by
  have last : Arrays.Keep r.middle t := r.result.site.saved r.result.body
  have prior : Arrays.Keep r.previous.previous.middle r.previous.middle :=
    r.previous.previous.result.site.saved r.previous.previous.result.body
  exact ((prior.trans r.previous.run.keep).trans last).2.1.trans (r.previous.previous.previous.key ptr)

theorem Terms.outside {area : Crypto.Baseline.Region} (held : j.Held area)
    (q : Crypto.Baseline.Address) (hit : area.Contains q)
    (free : ¬(stack u).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    t.mem.cells q = s.mem.cells q := by
  have room := r.bank.room
  have pool := fun bad => away ((Linear.pool_info room.space.valid room.ready).inside q bad)
  have out (k : Linear) : ¬(k.output l v).Contains q :=
    fun bad => away ((Linear.output_info k room).inside q bad)
  have scaled := r.previous.run.outside q free
    (fun bad => away ((Scaling.exponent_info room).1.inside q bad))
    (fun bad => away ((Accumulator.temporary_info room).1.inside q bad))
    (fun bad => away ((Columns.usable room.space.valid room.ready 8 (by decide)).inside q bad))
  have initial := r.previous.previous.previous.outside held q hit free away
  refine (r.result.frame.kept room r.result.body q free pool (out .scaled)).trans (scaled.trans ?_)
  exact (r.previous.previous.result.frame.kept room r.previous.previous.result.body q free pool
    (out .interpolant)).trans initial

theorem Terms.settings (d : ScalePlan j rom a) :
    TrustedSetupOfBytes.Settings l.settings t.mem v.setup := by
  have space := r.bank.room.space
  apply d.start.stored.keep space.valid.settings
  intro q hit
  exact r.outside d.start.held q hit
    (fun bad => space.inputs .settings q ⟨bad,hit⟩)
    (fun bad => (space.valid.stable .settings).1 q ⟨hit,bad⟩)

#print axioms Terms.pointFrame
#print axioms Terms.points
#print axioms Terms.key
#print axioms Terms.outside
#print axioms Terms.settings
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
