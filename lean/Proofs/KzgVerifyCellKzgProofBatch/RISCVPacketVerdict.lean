import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketHistory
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

open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
structure PacketPlan (j : Delivery image h outer) (rom : Rom) (a : Values) : Prop where
  start : ScalePlan j rom a
  resources : ∀ {history t}, Calculated j rom a history t → Packing.Plan outer c l v u t

inductive Verdict (j : Delivery image h outer) (rom : Rom) (a : Values) :
    BlsPairingCheck.RISCV64.Trace → CPU → Prop where
  | mk {history t tail m} (before : Calculated j rom a history t)
      (after : Packing.Complete outer c l v u t tail m) :
      Verdict j rom a (nativeEvents history ++ tail) m

variable {events : BlsPairingCheck.RISCV64.Trace} {m : CPU}

theorem Verdict.bound (r : Verdict j rom a events m) :
    events.length ≤ termCost j a + (Packing.cost c + 7 + BlsPairingCheck.RISCV64.instructionBound 2) := by
  cases r with
  | mk before after =>
    rw [List.length_append,nativeEvents,List.length_map]
    exact Nat.add_le_add before.bound after.bound

theorem Verdict.answer (r : Verdict j rom a events m) (d : PacketPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    m.pc = c.base + 1332#64 ∧ Finish.Answer l v m := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
