import Proofs.KzgRootsOfUnity.Qualified.RISCVPlatform
import Proofs.KzgVerifyCellKzgProofBatch.RISCVFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVExpansionRun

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

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
open Crypto.BlsG2Uncompress.RISCV64 (Stable)
open Entrance.Expansion (target)

inductive Generating (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | roots {i m x e n y} (run : SailRun env.schedule i m x e n y) :
      Generating ctx env i m x (nativeEvents e) n y

def RootWindows (ctx : Context) :=
  ∀ r : Routine, RAMWindow (r.address (target ctx.place .roots)) (byteLength r.bytes + 2)

theorem rootPacked (r : Routine) : ∀ c ∈ r.bytes, ChunkPacked c := by
  cases r <;> decide +kernel

theorem generate (accept : Contains child (Generating ctx)) (win : RootWindows ctx)
    (g : Rights ctx s) (call : Invocation (target ctx.place .roots) s 8192)
    (path : LinkedReplay (target ctx.place .roots) s ops t) :
    Flow ctx child s (nativeEvents ops) t := by
  have fixed := path.keeps_global_registers call.code
  have st : Stable s t := ⟨funext path.keeps_permission,path.keeps_readable,path.keeps_fixed⟩
  refine ⟨⟨fixed.1,fixed.2⟩,g.advance st,?_⟩
  intro env tick m x live
  let base := target ctx.place .roots
  have rights := path.borrowed_accesses g.perm.permissions
  have held : ∀ p, codeBytes base p → ctx.parent.protected p := by
    rintro _ ⟨r,j,hj,rfl⟩
    exact g.perm.permissions.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (call.exec r) j hj)
  have cells (i : Routine) (j : Nat) (hj : j < byteLength i.bytes + 2) :=
    live.agree.memory _ (held _ ⟨i,j,hj,rfl⟩)
  have code : LinkedCodeLoaded base x.mem := by
    refine ⟨?_,?_⟩
    · intro i j hj
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells i j (by omega)).symm)).trans
        (call.code.bytes i j hj)
    · intro i j hj
      have same := cells i j (by omega)
      simpa only [Arm64.Memory.perm, ← same] using call.code.readOnly i j hj
  have place (i : Routine) : ChunkCodePlacement i.bytes (i.address base) x.mem :=
    ⟨win i,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells i)).symm.trans
      (call.exec i),rootPacked i⟩
  obtain ⟨y,scheduled,agree⟩ := path.scheduled env.schedule tick live.agree
    (fun i hi a ha => within_scope (rights i hi a ha))
    (fun i j hj => held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨k,sail,state,sys⟩ := scheduled_transfer_preserves_system scheduled code place held
    env.ram rights live.board live.state
  exact ⟨k,y,.call (accept env (.roots sail)),⟨live.board.of_system sys,state,agree⟩,sys,nativeRights rights⟩

#print axioms rootPacked
#print axioms generate
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
