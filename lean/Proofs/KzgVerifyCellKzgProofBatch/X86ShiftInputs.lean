import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftRun

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
open Crypto.X86_64
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open X86 (Cpu)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

variable {c : Context} {l : Layout} {v : Input} {s u : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List Crypto.X86_64.Event} {out : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : Cpu}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.X86_64 (instructionBound)

variable {totals setup callLog domain : Events} {z : Cpu}

variable (r : Expanded j rom a xs log powers front body zero totals setup callLog domain t)

include r

theorem Expanded.keep : Arrays.Keep s t := by
  let d := r.weighted.previous.journey
  have first : Arrays.Keep d.middle r.weighted.previous.prior := d.result.site.saved d.result.body
  have second : Arrays.Keep r.weighted.middle r.middle := by
    exact r.weighted.result.site.saved r.weighted.result.body
  have one := (d.segment.saved.trans d.run.keep).trans first
  have two := (one.trans r.weighted.previous.clear.keep).trans r.weighted.previous.loop.keep
  exact (two.trans second).trans r.run.returned.2

theorem Expanded.outside {area : Crypto.Baseline.Region} (held : j.Held area)
    (q : Crypto.Baseline.Address) (hit : area.Contains q)
    (outside : ¬(stack u).full.Contains q) (free : ¬(l.scratch v).Contains q) :
    (byteView t.mem).cells q = (byteView s.mem).cells q := by
  have room := r.weighted.bank.room
  have space := room.space
  let d := r.weighted.previous.journey
  have col (i : Nat) (hi : i < 10) : ¬(Columns.area l v i).Contains q :=
    fun bad => free ((Columns.usable space.valid room.ready i (by omega)).inside q bad)
  have pool : ¬(Linear.pool l v).Contains q :=
    fun bad => free ((Linear.pool_info space.valid room.ready).inside q bad)
  have outfree (k : Linear) : ¬(Linear.output k l v).Contains q :=
    fun bad => free ((Linear.output_info k room).inside q bad)
  refine ((r.run.frame r.weighted.bank).outside space.room q outside
    (fun bad => free ((Shifts.usable room).inside q bad))).trans ?_
  refine (r.weighted.result.frame.kept room r.weighted.result.body q outside pool
    (outfree .commitments)).trans ?_
  refine (r.weighted.previous.loop.outside q outside (col 6 (by decide))).trans ?_
  refine (r.weighted.previous.clear.outside q outside (col 6 (by decide))).trans ?_
  refine (d.result.frame.kept room d.result.body q outside pool (outfree .proofs)).trans ?_
  refine (d.run.outside q outside (col 5 (by decide))).trans ?_
  refine (d.segment.kept held q hit).trans ?_
  refine (h.path.frame q outside).trans ?_
  exact Transcript.frame room p (byteView s.mem) q
    (fun bad => free ((Transcript.usable room).1.inside q bad))
    (fun bad => col 9 (by decide) ((Transcript.head_valid room).2 q bad))

theorem Expanded.entry (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (imageAt : Blocks.Installed c t) (held : j.Held l.indices.area)
    (stored : BatchImages.IndexCheck.Stored l.indices (.cell v) (byteView s.mem))
    (pointer : s.regs.get .r12 = Shifts.indices l v)
    (live : s.ms = none) (rights : Shift.Grants c .init t) :
    Shift.Entry c l v p a u t := by
  refine ⟨r.done.1,imageAt,r.done.2.1,Shifts.start ok (stored.keep ?_) r.done.2.2,
    r.keep.2.2.2.1.trans pointer,r.keep.2.2.2.2.2.2.2.trans live,rights⟩
  intro q hit
  have space := r.weighted.bank.room.space
  exact r.outside held q hit
    (fun bad => space.inputs .indices q ⟨bad,hit⟩)
    (fun bad => (space.valid.stable .indices).1 q ⟨hit,bad⟩)

#print axioms Expanded.keep
#print axioms Expanded.outside
#print axioms Expanded.entry
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
