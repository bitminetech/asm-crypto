import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationChain
import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateCycle
import Proofs.KzgVerifyCellKzgProofBatch.RISCVVisit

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

theorem interpScope (g : Rights ctx c.cpu)
    (inc : ∀ q, (scope base c.cpu).protected q → ctx.parent.protected q) :
    Included (fullScope base c.cpu) ctx.parent := by
  refine ⟨fun q hit => inc q (full_held hit),?_⟩
  intro q hit
  have write : c.cpu.mem.canWrite q 1 = true := by
    rcases hit with ((stack|table|poly)|slot)
    · exact c.ready.stackWrite _ stack
    · exact c.ready.tableWrite _ table
    · exact c.ready.polyWrite _ poly
    · exact c.basis.write _ slot
  exact g.perm.permissions.write q (by simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm] using write)

theorem interpPermissions (g : Rights ctx c.cpu) (run : Interp c schedule ops t)
    {keep : Addr → Prop} (covers : ∀ q, ctx.parent.protected q → keep q)
    (held : ∀ q, keep q → Holds schedule.schedule q) :
    (view (mask keep) t).mem.perm = c.cpu.mem.perm := by
  funext q
  by_cases h : keep q
  · rw [Arm64.Memory.perm,exclusive_cell (sc := mask keep) t q h]
    exact run.permissions (held q h)
  · have none : c.cpu.mem.perm q = none := by
      cases eq : c.cpu.mem.perm q with
      | none => rfl
      | some perm => exact absurd (covers q (g.perm.assigned q perm eq).1) h
    have miss : ¬(mask keep).protected q := fun p => p.elim (fun no => no) h
    rw [none,view,CPU.write]
    cases eq : t.mem.cells q with
    | none => simp [Arm64.Memory.perm,restrictMem,eq]
    | some pair =>
      obtain ⟨perm,byte⟩ := pair
      simp [Arm64.Memory.perm,restrictMem,restrictPerm,miss,eq]

noncomputable def adapted (e : FullEnvironment base c.cpu)
    (inc : ∀ q, (scope base c.cpu).protected q → ctx.parent.protected q)
    (env : Ambient ctx.parent) (tick : Nat) (live : Live ctx.parent m c.cpu x) :
    FullEnvironment base c.cpu :=
  { e with
    schedule := narrow (Rebase.enter env.schedule tick live.agree) inc
    machine := resumeRAM m c.cpu.mem
    board := live.board.replaceRAM _
    initial := Rebase.serialState live.agree live.state }

#print axioms interpScope
#print axioms interpPermissions
#print axioms adapted
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
