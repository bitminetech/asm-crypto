import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeVisit

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

variable {child : Extension ctx} {body : Events}

open Crypto.BlsClearCofactor.RISCV64 (Included)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_outside)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (Event scopeAt)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (retained row bytes)
open Crypto.BlsG2Decode.RISCV64 (nested)
open PointArgs (launch)
variable {env : Ambient ctx.parent} {tick : Nat} {m n d : Machine} {x y z : CPU}
    {r : PointRow} {es : List Event}

open Crypto.ARM64.Imported (CellsOnRange canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

abbrev entry (ctx : Context) (r : PointRow) (s : CPU) :=
  launch r.proof ctx.profile ctx.base s

theorem pointStart (g : Rights ctx s) (h : Validate.Start r ctx.profile ctx.base s)
    (live : Live ctx.parent m (entry ctx r s) x) :
    Validate.Start r ctx.profile ctx.base {s with mem := x.mem} ∧
    entry ctx r {s with mem := x.mem} = x := by
  have cells : CellsOnRange s.mem x.mem ctx.base (byteLength (Calls.bytes ctx.profile)) := by
    intro i hi
    have prot := g.perm.permissions.exec _ ((allPerm_true_iff _ _ _ _).mp h.access.executable i hi)
    exact (congrArg (fun mem : Arm64.Memory => mem.cells (ctx.base + BitVec.ofNat 64 i))
      h.enter.2.2.2).symm.trans (live.agree.memory _ prot)
  refine ⟨⟨h.placed,h.pc,?_,⟨h.access.align,?_⟩,h.index,h.input,h.array,h.frame⟩,?_⟩
  · intro i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells i hi))).symm.trans (h.image i hi)
  · exact (canExec_cells_eq _ _ _ _ cells).symm.trans h.access.executable
  · exact (launchMemory _ _ _ _ _).trans (swapMemory (ctx := ctx) live)

structure Landing (ctx : Context) (child : Extension ctx) (env : Ambient ctx.parent)
    (tick : Nat) (m : Machine) (s x : CPU) (r : PointRow) (n : Machine) (y : CPU) : Prop where
  front : Visit ctx child env tick m s x (nativeEvents (PointArgs.log r.proof s)) n (entry ctx r s) y
  start : Validate.Start r ctx.profile ctx.base {s with mem := y.mem}
  actual : entry ctx r {s with mem := y.mem} = y

theorem land (g : Rights ctx s) (h : Validate.Start r ctx.profile ctx.base s)
    (env : Ambient ctx.parent) (tick : Nat) (live : Live ctx.parent m s x) :
    ∃ n y, Landing ctx child env tick m s x r n y := by
  obtain ⟨n,y,visit⟩ := (Flow.wrapper (child := child) g h.enter.1).visit env tick live
  obtain ⟨start,actual⟩ := pointStart g h visit.live
  exact ⟨n,y,visit,start,actual⟩

#print axioms pointStart
#print axioms land
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
