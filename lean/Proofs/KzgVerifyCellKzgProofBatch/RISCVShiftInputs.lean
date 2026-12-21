import Proofs.KzgVerifyCellKzgProofBatch.RISCVShiftRun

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

variable (r : Expanded j rom a xs log powers front body zero totals setup callLog domain t)

open Crypto.RISCV64 (Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Combination (initial)

theorem initial_indices (b : CPU) : (Combination.before .proofs b).reg 19 = b.reg 19 := by
  simp (config := {decide := true}) [Combination.before,execute,initial,add,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.advance,CPU.write,CPU.put,CPU.reg]

include r

theorem Expanded.pointer : t.reg 19 = s.reg 19 := by
  let d := r.weighted.previous.journey
  have first := d.result.site.saved d.result.body
  have second : Arrays.Keep r.weighted.middle r.middle := r.weighted.result.site.saved r.weighted.result.body
  have one := d.segment.saved.trans d.run.keep
  have two := r.weighted.previous.clear.keep.trans r.weighted.previous.loop.keep
  exact ((two.trans second).trans r.run.returned.2).2.2.2.1.trans
    (first.2.2.2.1.trans ((initial_indices d.middle).trans one.2.2.2.1))

theorem Expanded.outside {area : Crypto.Baseline.Region} (held : j.Held area)
    (q : Crypto.Baseline.Address) (hit : area.Contains q)
    (outside : ¬(stack u).full.Contains q) (free : ¬(l.scratch v).Contains q) :
    t.mem.cells q = s.mem.cells q := by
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
  exact Transcript.frame room p s.mem q
    (fun bad => free ((Transcript.usable room).1.inside q bad))
    (fun bad => col 9 (by decide) ((Transcript.head_valid room).2 q bad))

theorem Expanded.entry (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (imageAt : Blocks.Installed c t) (held : j.Held l.indices.area)
    (stored : BatchImages.IndexCheck.Stored l.indices (.cell v) s.mem)
    (pointer : s.reg 19 = Shifts.indices l v) :
    Shift.Entry c l v p a u t := by
  refine ⟨r.done.1,imageAt,r.done.2.1,Shifts.start ok (stored.keep ?_) r.done.2.2,
    r.pointer.trans pointer⟩
  intro q hit
  have space := r.weighted.bank.room.space
  exact r.outside held q hit
    (fun bad => space.inputs .indices q ⟨bad,hit⟩)
    (fun bad => (space.valid.stable .indices).1 q ⟨hit,bad⟩)

#print axioms initial_indices
#print axioms Expanded.pointer
#print axioms Expanded.outside
#print axioms Expanded.entry
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
