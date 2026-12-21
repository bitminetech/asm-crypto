import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationScope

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

open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.BlsHashToG2Point.RISCV64.Stages (exclusive_cell)
open Crypto.Kzg.Interpolate.RISCV64 (FullCall FullEnvironment fullScope scope full_held narrow)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
open Crypto.BlsClearCofactor.RISCV64 (Included)
open Entrance.Integrate (target Request entered)
local notation "Interp" => Crypto.Kzg.Interpolate.RISCV64.Native
local notation "mask" => Crypto.Kzg.Interpolate.RISCV64.retained
variable {base : Addr} {c : FullCall base} {schedule : FullEnvironment base c.cpu}
  {env : Ambient ctx.parent} {m n : Machine} {x z : CPU} {tick : Nat}

inductive Interpolating (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | run {i m x e n y} (path : Rebase.Chain env.schedule i m x e n y) :
      Interpolating ctx env i m x (nativeEvents e) n y

theorem interpolation (accept : Contains child (Interpolating ctx))
    (g : Rights ctx c.cpu) (live : Live ctx.parent m c.cpu x)
    (inc : ∀ q, (scope base c.cpu).protected q → ctx.parent.protected q)
    {keep : Addr → Prop} (covers : ∀ q, ctx.parent.protected q → keep q)
    (inside : ∀ q, keep q → ctx.parent.protected q)
    (run : Interp c (adapted schedule inc env tick live) ops t)
    (code : Entrance.Blocks.Installed ctx.place (view (mask keep) t)) :
    ∃ n, Visit ctx child env tick m c.cpu x (nativeEvents ops) n (view (mask keep) t) t := by
  have held : ∀ q, keep q → Holds (adapted schedule inc env tick live).schedule q :=
    fun q h i s => ((Rebase.enter env.schedule tick live.agree).preserves i s q (inside q h)).symm
  have perm := interpPermissions g run covers held
  obtain ⟨last,chain,state,system,pos,access⟩ := Rebase.chain run
  have sync : Rebase.SameStep (adapted schedule inc env tick live).schedule env.schedule tick 0
      (adapted schedule inc env tick live).machine c.cpu m x := by
    have h := Rebase.enter_step (m := m) env.schedule tick live.agree
    exact ⟨h.cpu,h.ram,h.system,h.past⟩
  have later : Rebase.Tail (adapted schedule inc env tick live).schedule env.schedule tick :=
    fun j hj a => Rebase.enter_tail env.schedule tick live.agree j hj a
  obtain ⟨_,_,path,final⟩ := chain.shift later sync
  obtain ⟨rfl,rfl⟩ := final.past (by omega)
  have sys := sync.system.trans system
  have fixed := run.returned.fixedRegisters
  refine ⟨_,.call (accept env (.run path)),
    ⟨live.board.of_system sys,state,⟨rfl,rfl,?_⟩⟩,sys,
    nativeRights ((interpScope g inc).permissions access),
    ⟨perm.trans g.domain,g.perm.keep perm,code.1.bytes,?_⟩,
    ⟨fixed _ (by decide),fixed _ (by decide)⟩⟩
  · exact fun q h => exclusive_cell t q (sc := mask keep) (covers q h)
  · rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun perm)]
    exact g.text.executable

#print axioms interpolation
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
