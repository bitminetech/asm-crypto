import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationInterpolant
import Proofs.KzgVerifyCellKzgProofBatch.LinearInterpolant
import Proofs.KzgTrustedSetupOfBytes.Protection
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Arm64 (State)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List Crypto.ARM64.Imported.InstructionObservation} {out : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : State}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.ARM64 (instructionBound)

variable {totals setup callLog domain : Events} {z : State}

variable {shifts reset rows : Events}
variable (r : Integrated j rom a xs log powers front body zero totals setup callLog domain shifts reset rows t)

include r

theorem Integrated.outside {area : Crypto.Baseline.Region} (held : j.Held area)
    (q : Crypto.Baseline.Address) (hit : area.Contains q)
    (outside : ¬(stack u).full.Contains q) (free : ¬(l.scratch v).Contains q) :
    t.mem.cells q = s.mem.cells q := by
  have room := r.run.done.bank.room
  refine (r.run.outside q (held q hit).1 outside free).trans ?_
  refine (r.cleared.run.outside q outside (fun bad =>
    free ((Accumulator.usable room).inside q bad))).trans ?_
  refine (r.cleared.shifted.run.outside q (fun bad =>
    free ((Columns.usable room.space.valid room.ready 7 (by decide)).inside q bad))).trans ?_
  exact r.cleared.shifted.expanded.outside held q hit outside free

theorem Integrated.settings (held : j.Held l.setup)
    (stored : TrustedSetupOfBytes.Settings l.settings s.mem v.setup) :
    TrustedSetupOfBytes.Settings l.settings t.mem v.setup := by
  have space := r.run.done.bank.room.space
  apply stored.keep space.valid.settings
  intro q hit
  exact r.outside held q hit
    (fun bad => space.inputs .settings q ⟨bad,hit⟩)
    (fun bad => (space.valid.stable .settings).1 q ⟨hit,bad⟩)

theorem Integrated.key (ptr : s.readReg64 .x19 = l.settings) : t.readReg64 .x19 = l.settings := by
  have tail := (r.cleared.shifted.run.keep.trans r.cleared.run.keep).trans r.run.keep
  refine tail.2.1.trans ?_
  exact r.cleared.shifted.expanded.keep.2.1.trans ptr

theorem Integrated.pointer : t.readReg64 .x28 = (Accumulator.area l v).base := by
  cases r.run with
  | finish reach _ _ => exact reach.cursor.effect.2.2.2.1.trans reach.cursor.sum

#print axioms Integrated.pointer
#print axioms Integrated.outside
#print axioms Integrated.settings
#print axioms Integrated.key
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
