import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearPair
import Proofs.KzgVerifyImpl.RISCVAmbient

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.CombinationSchedule
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom request instructionBound)

open Combination (Call)

variable {ctx : Context} {rom : Rom} {l : Linear} {r : Region} {n : Nat}
    {s t : CPU} {e : Events} {a : Batch}

open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Kzg.G1Lincomb.RISCV64 (images Piece SailRun scheduled_transfer_preserves_system)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents nativeRights)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.BlsG2Uncompress.RISCV64 (Stable)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Allowed)
open Crypto.Keccak256 (byteLength)

theorem stable {ι : Type} {im : Crypto.RISCV64.Linked.Images ι} (h : Crypto.RISCV64.Linked.Replay im s e t) :
    Stable s t := by
  induction h with
  | nil => exact .refl _
  | @step s t r op es _ ok _ ih =>
    refine Stable.trans ⟨funext (op.permissions s),?_,fun p => op.protected_cell s p ok⟩ ih
    cases op with
    | core i => exact i.keeps_read s
    | shiftRight => exact fun _ _ h => h

theorem execute (site : LinearStage.Site ctx rom l r n s) (run : Combination.Run site.child a e t)
    (g : ScopedPermissions ctx.parent site.cpu.mem)
    (env : Ambient ctx.parent) (tick : Nat) {m : Machine} {x : CPU}
    (live : Live ctx.parent m site.cpu x) :
    ∃ k y, SailRun site.cpu env.schedule tick m x e k y ∧ Live ctx.parent k t y ∧
      SystemRegistersAgree m k ∧ Allowed ctx.parent (nativeEvents e) := by
  have res := site.resources
  have rights := run.path.borrowed_accesses g
  have cells (i : Piece) (j : Nat) (hj : j < byteLength ((images site.cpu).bytes i) + 2) :=
    live.agree.memory _ (res.held _ ⟨i,j,hj,rfl⟩)
  have code : Loaded (images site.cpu) x.mem := by
    refine ⟨?_,?_⟩
    · intro i j hj
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells i j (by omega)).symm)).trans
        (res.loaded.bytes i j hj)
    · intro i j hj
      have same := cells i j (by omega)
      simpa only [Arm64.Memory.perm, ← same] using res.loaded.readOnly i j hj
  have place (i : Piece) : ChunkCodePlacement ((images site.cpu).bytes i) ((images site.cpu).address i) x.mem :=
    ⟨(res.placed i).window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells i)).symm.trans
      (res.placed i).executable,(res.placed i).packed⟩
  obtain ⟨y,path,agree⟩ := run.path.scheduled env.schedule tick live.agree
    (fun i hi a ha => within_scope (rights i hi a ha))
    (fun i j hj => res.held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨k,sail,state,sys⟩ := scheduled_transfer_preserves_system site.cpu path code place
    res.held env.ram rights live.board live.state
  exact ⟨k,y,sail,⟨live.board.of_system sys,state,agree⟩,sys,nativeRights rights⟩

#print axioms stable
#print axioms execute
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.CombinationSchedule
