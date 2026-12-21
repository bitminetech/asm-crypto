import Proofs.KzgVerifyCellKzgProofBatch.X86VerdictPublish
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
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {bindingImage : Crypto.Kzg.CellChallenge.X86_64.Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery bindingImage h outer} {xs log : List Crypto.X86_64.Event} {out : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : Cpu}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.X86_64 (instructionBound)

variable {totals setup callLog domain : Events} {z : Cpu}

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

variable {events : Events} {m : Cpu}

open X86 (canonical)
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (stackMemory locals)

structure Restore (c : Context) (u s : Cpu) : Prop where
  image : Blocks.Installed c s
  save : SavedExit u s
  head : Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s Finish.status
  tail : Blocks.Allowed c .restore (Epilogue.mark s)

structure SuccessPlan (j : Delivery bindingImage h outer) (rom : Rom) (a : Values) : Prop where
  packet : PacketPlan j rom a
  inputs : ∀ i, j.Held (l.source i)
  entry : Entry l v u
  restore : ∀ {events m}, Verdict j rom a events m → Restore c u m

inductive Success (j : Delivery bindingImage h outer) (rom : Rom) (a : Values) :
    Events → Cpu → Prop where
  | mk {events m} (r : Verdict j rom a events m)
      (path : Blocks.Path c m (Epilogue.events m) (Epilogue.finish m)) :
      Success j rom a (events ++ (Epilogue.events m)) (Epilogue.finish m)

theorem Success.bound (r : Success j rom a events t) :
    events.length ≤ termCost j a + (Packing.cost c + 4 + BlsPairingCheck.X86_64.instructionBound 2) + 9 := by
  cases r with
  | mk before _ =>
    rw [List.length_append,Epilogue.length]
    exact Nat.add_le_add_right before.bound _

theorem Success.publish (r : Success j rom a events t) (d : SuccessPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    PublishedExit l v u t := by
  cases r with
  | mk before _ =>
    exact (before.publish d.packet ok (d.restore before).save d.entry).1

theorem SuccessPlan.ready (d : SuccessPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (r : Verdict j rom a events m) : Epilogue.Ready c m := by
  have z := d.restore r
  exact ⟨z.image,(r.answer d.packet ok).1,r.stackPost.2,z.head,z.tail⟩

theorem SuccessPlan.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery bindingImage g other}
    (d : SuccessPlan j rom a) (e : SuccessPlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w) :
    ∃ xs m n, Success j rom a xs m ∧ Success right rom a xs n := by
  obtain ⟨_,m,n,b,f⟩ := d.packet.paired e.packet ok same
  have first := d.ready ok b
  have second := e.ready ok f
  have eq : m.regs.get .rsp = n.regs.get .rsp := by
    rw [b.stackPost.1,f.stackPost.1,same]
  refine ⟨_,_,Epilogue.finish n,.mk b first.path,?_⟩
  rw [first.trace second eq]
  exact .mk f second.path

#print axioms Success.bound
#print axioms Success.publish
#print axioms SuccessPlan.ready
#print axioms SuccessPlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
