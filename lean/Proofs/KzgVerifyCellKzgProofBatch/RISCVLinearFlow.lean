import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearNative
import Proofs.KzgG1Lincomb.RISCVPlatform
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVHashFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCombinationJourney

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Entrance
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open Entrance.Challenge (Invocation Delivery)
variable {img : Image} {rom : Rom} {a : Values}
  {es : Array CellChallenge.Entry} {h : Invocation ctx.place l v u p ys ps es s}
  {j : Delivery img h ctx.parent} {xs log weight front zero totals setup callLog domain shifts reset rowsLog
    args resultLog weights layout final : Events}

open Crypto.RISCV64.Linked (Loaded)
open Crypto.Kzg.G1Lincomb.RISCV64 (images Piece SailRun scheduled_transfer_preserves_system codeBytes)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.CombinationSchedule (stable)

inductive Combining (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | call {i m x e n y} (k : Linear) (entry : CPU) (pc : entry.pc =
      CellRoutine.target (Combination.call k) ctx.place.base)
      (run : SailRun entry env.schedule i m x e n y) :
      Combining ctx env i m x (nativeEvents e) n y

theorem linear {k : Linear} {z : Linear.Header} {call : Combination.Child.Call rom k l v a z s}
    {n size : Nat} (accept : Contains child (Combining ctx)) (g : Rights ctx s)
    (pc : s.pc = CellRoutine.target (Combination.call k) ctx.place.base)
    (res : Combination.Child.Access rom s n size)
    (run : Combination.Child.Run call ops t) : Flow ctx child s (nativeEvents ops) t := by
  have fixed := Crypto.Kzg.G1Lincomb.RISCV64.replay_platform _ _ _ run.path res.loaded
  refine ⟨⟨fixed _ (.inl rfl),fixed _ (.inr rfl)⟩,g.advance (stable run.path),?_⟩
  intro env tick m x live
  have held : ∀ q, codeBytes s q → ctx.parent.protected q := by
    rintro _ ⟨i,j,hj,rfl⟩
    exact g.perm.permissions.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp
      (res.placed i).executable j hj)
  have rights := run.path.borrowed_accesses g.perm.permissions
  have cells (i : Piece) (j : Nat) (hj : j < byteLength ((images s).bytes i) + 2) :=
    live.agree.memory _ (held _ ⟨i,j,hj,rfl⟩)
  have code : Loaded (images s) x.mem := by
    refine ⟨?_,?_⟩
    · intro i j hj
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells i j (by omega)).symm)).trans
        (res.loaded.bytes i j hj)
    · intro i j hj
      have same := cells i j (by omega)
      simpa only [Arm64.Memory.perm, ← same] using res.loaded.readOnly i j hj
  have place (i : Piece) : ChunkCodePlacement ((images s).bytes i) ((images s).address i) x.mem :=
    ⟨(res.placed i).window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells i)).symm.trans
      (res.placed i).executable,(res.placed i).packed⟩
  obtain ⟨y,path,agree⟩ := run.path.scheduled env.schedule tick live.agree
    (fun i hi a ha => within_scope (rights i hi a ha))
    (fun i j hj => held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨k,sail,state,sys⟩ := scheduled_transfer_preserves_system s path code place
    held env.ram rights live.board live.state
  exact ⟨k,y,.call (accept env (.call _ s pc sail)),⟨live.board.of_system sys,state,agree⟩,sys,nativeRights rights⟩


theorem combination {k : Linear} {z : Linear.Header}
    (accept : Contains child (Combining ctx)) (g : Rights ctx s)
    (site : Combination.Site ctx.place rom k l v a z u s)
    (path : Blocks.Path ctx.place s ops (Combination.launch ctx.place k s))
    (run : Combination.Child.Run site.child body t) :
    Flow ctx child s (nativeEvents (ops ++ body)) t := by
  have first := Flow.wrapper (child := child) g path
  simpa only [nativeEvents,List.map_append] using
    first.append (linear accept first.next site.setup.launched.2.1 site.access run)

theorem firstTerm (hash : Contains child (Hashing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (g : Rights ctx s) (text : j.Text)
    (r : Delivery.Journey j rom a xs log weight front body t) :
    Flow ctx child s (nativeEvents (xs ++ log ++ weight ++ front ++ body)) t := by
  have first := digest hash g text r.segment
  have second := first.append (powers mul first.next r.run)
  simpa only [nativeEvents,List.map_append,List.append_assoc] using
    second.append (combination g1 second.next r.result.site r.result.path r.result.body)

#print axioms linear
#print axioms combination
#print axioms firstTerm
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
