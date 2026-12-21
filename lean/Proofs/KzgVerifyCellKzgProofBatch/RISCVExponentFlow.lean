import Proofs.KzgFrPow.RISCVRegisterFrame
import Proofs.KzgVerifyCellKzgProofBatch.RISCVFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleRun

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

open Crypto.Kzg.FrPow.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
open Crypto.BlsG2Uncompress.RISCV64 (Stable)
open Entrance.Scale (powBase)

inductive Exponentiating (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | pow {i m x e n y} (run : SailRun env.schedule i m x e n y) :
      Exponentiating ctx env i m x (nativeEvents e) n y

def PowerWindows (ctx : Context) :=
  ∀ r : Routine, RAMWindow (r.address (powBase ctx.place)) (byteLength r.bytes + 2)

theorem powerPacked (r : Routine) : ∀ c ∈ r.bytes, ChunkPacked c := by
  cases r <;> decide +kernel

theorem exponentStable {base} (path : LinkedReplay base s ops t) : Stable s t := by
  induction path with
  | nil => exact .refl _
  | @step a b r op es _ allowed _ ih =>
    have read := (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op.core op).readable a
    exact Stable.trans ⟨funext (op.permissions a),read,fun p => op.protected_cell a p allowed⟩ ih

theorem exponentiate (accept : Contains child (Exponentiating ctx)) (win : PowerWindows ctx)
    (g : Rights ctx s) (call : Invocation (powBase ctx.place)) (eq : call.cpu = s)
    (path : LinkedReplay (powBase ctx.place) s ops t) :
    Flow ctx child s (nativeEvents ops) t := by
  have code0 := call.code
  have fetch := call.exec
  rw [eq] at code0 fetch
  have fixed := path.keeps_global_registers code0
  have st := exponentStable path
  refine ⟨⟨fixed.1,fixed.2⟩,g.advance st,?_⟩
  intro env tick m x live
  let base := powBase ctx.place
  have rights := path.borrowed_accesses g.perm.permissions
  have held : ∀ p, codeBytes base p → ctx.parent.protected p := by
    rintro _ ⟨r,j,hj,rfl⟩
    exact g.perm.permissions.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (fetch r) j hj)
  have cells (i : Routine) (j : Nat) (hj : j < byteLength i.bytes + 2) :=
    live.agree.memory _ (held _ ⟨i,j,hj,rfl⟩)
  have code : LinkedCodeLoaded base x.mem := by
    refine ⟨?_,?_⟩
    · intro i j hj
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells i j (by omega)).symm)).trans
        (code0.bytes i j hj)
    · intro i j hj
      have same := cells i j (by omega)
      simpa only [Arm64.Memory.perm, ← same] using code0.readOnly i j hj
  have place (i : Routine) : ChunkCodePlacement i.bytes (i.address base) x.mem :=
    ⟨win i,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells i)).symm.trans
      (fetch i),powerPacked i⟩
  obtain ⟨y,scheduled,agree⟩ := path.scheduled env.schedule tick live.agree
    (fun i hi a ha => within_scope (rights i hi a ha))
    (fun i j hj => held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨k,sail,state,sys⟩ := scheduled_transfer_preserves_system scheduled code place held
    env.ram rights live.board live.state
  exact ⟨k,y,.call (accept env (.pow sail)),⟨live.board.of_system sys,state,agree⟩,sys,nativeRights rights⟩


#print axioms powerPacked
#print axioms exponentStable
#print axioms exponentiate
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
