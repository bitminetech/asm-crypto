import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketHistory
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


structure PacketPlan (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  start : ScalePlan j rom a
  resources : ∀ {history t}, Calculated j rom a history t → Packing.Plan c l v u t

inductive Verdict (j : Delivery image h outer) (rom : Rom) (a : Values) :
    Events → Crypto.ARM64.CallFrame.State → Prop where
  | mk {history t tail m} (before : Calculated j rom a history t)
      (after : Packing.Complete c l v u t tail m) :
      Verdict j rom a (history ++ tail) m

variable {events : Events} {m : Crypto.ARM64.CallFrame.State}

theorem Verdict.bound (r : Verdict j rom a events m) :
    events.length ≤ termCost j a + (Packing.cost c + 5 + BlsPairingCheck.ARM64.instructionBound 2) := by
  cases r with
  | mk before after =>
    rw [List.length_append]
    exact Nat.add_le_add before.bound after.bound

theorem Verdict.answer (r : Verdict j rom a events m) (d : PacketPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    m.cpu.pc = c.base + 1836#64 ∧ Finish.Answer l v m.cpu := by
  cases r with
  | mk before after => exact after.answer ok (before.inputs d.start)

theorem PacketPlan.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery image g other}
    (d : PacketPlan j rom a) (e : PacketPlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ history m n, Verdict j rom a history m ∧ Verdict right rom a history n := by
  obtain ⟨_,_,_,b,f⟩ := d.start.calculated e.start ok same
  obtain ⟨_,_,_,r,q⟩ := (d.resources b).paired (e.resources f) same ok
    (b.inputs d.start) (f.inputs e.start)
  exact ⟨_,_,_,.mk b r,.mk f q⟩

#print axioms Verdict.bound
#print axioms Verdict.answer
#print axioms PacketPlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
