import Proofs.KzgVerifyCellKzgProofBatch.RISCVVerdictPublish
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
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {bindingImage : Crypto.Kzg.CellChallenge.RISCV64.Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery bindingImage h outer} {xs log : List (List Crypto.RISCV64.Access)} {out : (CPU × Crypto.RISCV64.SailPort.Machine)}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : CPU}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.RISCV64 (instructionBound)

variable {totals setup callLog domain : Events} {z : CPU}

open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {events : BlsPairingCheck.RISCV64.Trace} {m : CPU}

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute frameSlotAddress savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (stackMemory locals)

structure Restore (c : Context) (u s : CPU) : Prop where
  image : Blocks.Installed c s
  save : SavedExit u s
  head : Crypto.AES128CTR.RISCV64.DataGrants (Finish.status.map Blocks.lower) s
  tail : Blocks.Allowed c .restore (Epilogue.mark s)

structure SuccessPlan (j : Delivery bindingImage h outer) (rom : Rom) (a : Values) : Prop where
  packet : PacketPlan j rom a
  inputs : ∀ i, j.Held (l.source i)
  restore : ∀ {events m}, Verdict j rom a events m → Restore c u m

inductive Success (j : Delivery bindingImage h outer) (rom : Rom) (a : Values) :
    BlsPairingCheck.RISCV64.Trace → CPU → Prop where
  | mk {events m} (r : Verdict j rom a events m)
      (path : Blocks.Path c m (Epilogue.events m) (Epilogue.finish m)) :
      Success j rom a (events ++ nativeEvents (Epilogue.events m)) (Epilogue.finish m)

theorem Success.bound (r : Success j rom a events t) :
    events.length ≤ termCost j a + (Packing.cost c + 7 + BlsPairingCheck.RISCV64.instructionBound 2) + 17 := by
  cases r with
  | mk before _ =>
    rw [List.length_append,nativeEvents,List.length_map,Epilogue.length]
    exact Nat.add_le_add_right before.bound _

theorem Success.publish (r : Success j rom a events t) (d : SuccessPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    PublishedExit l v u t := by
  cases r with
  | mk before _ =>
    exact (before.publish d.packet ok (d.restore before).save).1

theorem SuccessPlan.ready (d : SuccessPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (r : Verdict j rom a events m) : Epilogue.Ready c m := by
  have z := d.restore r
  exact ⟨z.image,(r.answer d.packet ok).1,z.head,z.tail⟩

theorem SuccessPlan.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery bindingImage g other}
    (d : SuccessPlan j rom a) (e : SuccessPlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs m n, Success j rom a xs m ∧ Success right rom a xs n := by
  obtain ⟨_,m,n,b,f⟩ := d.packet.paired e.packet ok same
  have first := d.ready ok b
  have second := e.ready ok f
  have eq : m.reg 2 = n.reg 2 := by
    rw [b.stackPost,f.stackPost,same]
  refine ⟨_,_,Epilogue.finish n,.mk b first.path,?_⟩
  rw [first.trace second eq]
  exact .mk f second.path

#print axioms Success.bound
#print axioms Success.publish
#print axioms SuccessPlan.ready
#print axioms SuccessPlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
