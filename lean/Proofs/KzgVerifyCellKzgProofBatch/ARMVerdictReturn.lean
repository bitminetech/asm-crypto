import Proofs.KzgVerifyCellKzgProofBatch.ARMVerdictPublish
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
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {bindingImage : Crypto.Kzg.CellChallenge.ARM64.Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery bindingImage h outer} {xs log : List Crypto.ARM64.Imported.InstructionObservation} {out : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : State}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.ARM64 (instructionBound)

variable {totals setup callLog domain : Events} {z : State}



variable {events : Events} {m : Crypto.ARM64.CallFrame.State}

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open Crypto.Kzg.BatchImages.ARM64

structure Restore (c : Context) (u s : State) : Prop where
  image : Blocks.Installed c s
  save : SavedExit u s
  read : ExitTrace.Readable s

structure SuccessPlan (j : Delivery bindingImage h outer) (rom : Rom) (a : Values) : Prop where
  packet : PacketPlan j rom a
  inputs : ∀ i, j.Held (l.source i)
  restore : ∀ {events m}, Verdict j rom a events m → Restore c u m.cpu

inductive Success (j : Delivery bindingImage h outer) (rom : Rom) (a : Values) :
    Events → State → Prop where
  | mk {events m} (r : Verdict j rom a events m)
      (path : Blocks.Path c m.cpu (Epilogue.events m.cpu) (Epilogue.finish m.cpu)) :
      Success j rom a (events ++ (Epilogue.events m.cpu)) (Epilogue.finish m.cpu)

theorem Success.bound (r : Success j rom a events t) :
    events.length ≤ termCost j a + (Packing.cost c + 5 + BlsPairingCheck.ARM64.instructionBound 2) + 9 := by
  cases r with
  | mk before _ =>
    rw [List.length_append,Epilogue.length]
    exact Nat.add_le_add_right before.bound _

theorem Success.publish (r : Success j rom a events t) (d : SuccessPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) :
    PublishedExit l v u t := by
  cases r with
  | mk before _ =>
    exact (before.publish d.packet ok (d.restore before).save (d.restore before).read).1

theorem SuccessPlan.ready (d : SuccessPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (r : Verdict j rom a events m) : Epilogue.Ready c m.cpu := by
  have z := d.restore r
  exact ⟨z.image,(r.answer d.packet ok).1,r.stackPost.2,z.read⟩

theorem SuccessPlan.paired {other : Crypto.Baseline.BorrowScope}
    {g : Invocation c l v w p ys ps es t} {right : Delivery bindingImage g other}
    (d : SuccessPlan j rom a) (e : SuccessPlan right rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a) (same : stack u = stack w)
    (ret : (frameMem u 96).read64 (u.sp - 96#64 + 8#64) =
      (frameMem w 96).read64 (w.sp - 96#64 + 8#64)) :
    ∃ xs m n, Success j rom a xs m ∧ Success right rom a xs n := by
  obtain ⟨_,m,n,b,f⟩ := d.packet.paired e.packet ok same
  have first := d.ready ok b
  have second := e.ready ok f
  have eq : m.cpu.sp = n.cpu.sp := by
    rw [b.stackPost.1,f.stackPost.1,same]
  have back : m.cpu.mem.read64 (frameBase .cell m.cpu + 8#64) =
      n.cpu.mem.read64 (frameBase .cell n.cpu + 8#64) := by
    rw [b.landing,f.landing,(d.restore b).save.link,(e.restore f).save.link,ret]
  refine ⟨_,_,Epilogue.finish n.cpu,.mk b first.path,?_⟩
  rw [first.trace second eq back]
  exact .mk f second.path

#print axioms Success.bound
#print axioms Success.publish
#print axioms SuccessPlan.ready
#print axioms SuccessPlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
