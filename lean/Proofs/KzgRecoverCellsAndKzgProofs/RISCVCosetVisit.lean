import Proofs.KzgRecoverCellsAndKzgProofs.RISCVVisit
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCosetSerial
import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationVisit

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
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
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.BlsClearCofactor.RISCV64 (Included)
variable {env : Ambient ctx.parent} {tick : Nat} {m n q : Machine} {x y z : CPU}
    {other : Ambient ctx.parent} {a b first second : CPU}

open Entrance
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
open Crypto.Kzg.CosetFft.RISCV64 (Call scope Environment Verified)
open Crypto.Kzg.Interpolate.RISCV64 (narrow)
variable {base : Addr} {c : Call base} {schedule : Environment base c.cpu}

def ProtectedText (ctx : Context) :=
  ∀ j < Crypto.Keccak256.byteLength (Calls.bytes .recover),
    ¬ctx.parent.exclusive (ctx.place.base + BitVec.ofNat 64 j)

inductive Twisting (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | run {i m x e n y} (path : Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase.Chain env.schedule i m x e n y) :
      Twisting ctx env i m x (nativeEvents e) n y

noncomputable def adapted (e : Environment base c.cpu)
    (inc : Included (scope base c.cpu) ctx.parent)
    (env : Ambient ctx.parent) (tick : Nat) (live : Live ctx.parent m c.cpu x) :
    Environment base c.cpu :=
  { e with
    schedule := narrow (Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase.enter env.schedule tick live.agree) inc.protectedAt
    machine := resumeRAM m c.cpu.mem
    board := live.board.replaceRAM _
    initial := Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase.serialState live.agree live.state }

theorem cosetVisit (accept : Contains child (Twisting ctx)) (text : ProtectedText ctx)
    (g : Rights ctx c.cpu) (live : Live ctx.parent m c.cpu x)
    (inc : Included (scope base c.cpu) ctx.parent)
    (run : Verified c (adapted (c := c) schedule inc env tick live) ops t) :
    ∃ n, Visit ctx child env tick m c.cpu x (nativeEvents ops) n (Cosets.returned base c.cpu t) t := by
  have perm := Cosets.permissions run
  obtain ⟨last,chain,state,system,pos⟩ := Cosets.chain run
  have sync : Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase.SameStep (adapted (c := c) schedule inc env tick live).schedule env.schedule tick 0
      (adapted (c := c) schedule inc env tick live).machine c.cpu m x := by
    have h := Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase.enter_step (m := m) env.schedule tick live.agree
    exact ⟨h.cpu,h.ram,h.system,h.past⟩
  have later : Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase.Tail (adapted (c := c) schedule inc env tick live).schedule env.schedule tick :=
    fun j hj a => Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase.enter_tail env.schedule tick live.agree j hj a
  obtain ⟨_,_,path,final⟩ := chain.shift later sync
  obtain ⟨rfl,rfl⟩ := final.past (by omega)
  have sys := sync.system.trans system
  have fixed := run.result.fixedRegisters
  refine ⟨_,.call (accept env (.run path)),
    ⟨live.board.of_system sys,state,⟨rfl,rfl,?_⟩⟩,sys,
    nativeRights (inc.permissions run.accesses),
    ⟨perm.trans g.domain,g.perm.keep perm,?_,?_⟩,
    ⟨fixed _ (by decide),fixed _ (by decide)⟩⟩
  · intro p hp
    by_cases h : (scope base c.cpu).exclusive p
    · exact Cosets.owned h
    · have held : Crypto.Kzg.ComputeCells.RISCV64.Holds
          (adapted (c := c) schedule inc env tick live).schedule p :=
        fun j a => ((Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase.enter env.schedule tick live.agree).preserves j a p hp).symm
      exact (Cosets.outside h).trans (Cosets.frame_eq run held h).symm
  · intro i hi
    have same := Cosets.outside (base := base) (s := c.cpu) (t := t)
      (fun h => text i hi (inc.exclusiveAt _ h))
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ same)).trans (g.text.loaded i hi)
  · rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun perm)]
    exact g.text.executable

#print axioms adapted
#print axioms cosetVisit
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
