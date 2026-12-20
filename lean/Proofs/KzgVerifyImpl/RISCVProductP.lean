import Proofs.KzgVerifyImpl.RISCVGrants
import Proofs.BlsG1Mul.RISCVStandardSailTransfer
import Proofs.BlsG1Mul.RISCVStandardSailImages

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages.ProductP

open Crypto.BlsClearCofactor.RISCV64 (Ambient Permits Live)
open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr Access)

open Crypto.BlsG2Uncompress.RISCV64 (TextImage)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : List (List Access)} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

structure Program (scope : BorrowScope) (entry : CPU) (s : CPU) : Prop where
  code : Loaded (imagesAt entry) s.mem
  place : ∀ r, ChunkCodePlacement ((imagesAt entry).bytes r) ((imagesAt entry).address r) s.mem
  held : ∀ p, codeBytes entry p → scope.protected p

theorem Program.lift (pr : Program scope entry s)
    (agree : ∀ p, codeBytes entry p → s.mem.cells p = t.mem.cells p) :
    Program scope entry t := by
  have cells (r : Crypto.BlsG1Mul.Standard.RISCV64.Image) (i : Nat) (hi : i < byteLength ((imagesAt entry).bytes r)+2) :=
    agree _ ⟨r,i,hi,rfl⟩
  refine ⟨⟨?_,?_⟩,?_,pr.held⟩
  · intro r i hi
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells r i (by omega)).symm)).trans
      (pr.code.bytes r i hi)
  · intro r i hi
    have h := cells r i (by omega)
    simpa only [Arm64.Memory.perm, ← h] using pr.code.readOnly r i hi
  · intro r
    exact ⟨(pr.place r).window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells r)).symm.trans
      (pr.place r).executable,(pr.place r).packed⟩


theorem installed (loaded : Loaded (imagesAt s) s.mem)
    (exec : ∀ i, s.mem.canExec ((imagesAt s).address i) (byteLength ((imagesAt s).bytes i) + 2) = true)
    (k : Grants scope p s) (ambient : Ambient scope) :
    Program scope s s := by
  have code (i : Crypto.BlsG1Mul.Standard.RISCV64.Image) : TextImage ((imagesAt s).bytes i) ((imagesAt s).address i)
      (BlsFp6Mul.RISCV64.view scope s) := by
    rw [k.identity]
    exact ⟨loaded.bytes i,exec i⟩
  have region (i : Crypto.BlsG1Mul.Standard.RISCV64.Image) := (code i).schedule (image_packed s i) ambient.ram
  refine ⟨loaded,fun i => (region i).placed,?_⟩
  rintro _ ⟨i,j,h,rfl⟩
  exact (region i).held j h

theorem walk (ctx : Ambient scope) (tick : Nat) (pr : Program scope entry s)
    (run : Crypto.RISCV64.Linked.Replay (imagesAt entry) s e t) (rights : Permits scope e)
    (now : Live scope m s a) :
    ∃ n b, Crypto.RISCV64.Linked.Scheduled (imagesAt entry) ctx.schedule tick a e b ∧
      SailRun ctx.schedule tick m a e n b ∧ Live scope n t b ∧ SystemRegistersAgree m n := by
  have physical := pr.lift (t := a) (fun p h => now.agree.memory p (pr.held p h))
  obtain ⟨out,run',same⟩ := run.scheduled ctx.schedule tick now.agree
    (fun row hr x hx => Crypto.HMACSHA256.RISCV64.within_scope (rights row hr x hx))
    (fun r i hi => pr.held _ ⟨r,i,Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨n,sail,view,regs⟩ := scheduled_transfer_preserves_system entry run' physical.code
    physical.place pr.held ctx.ram rights now.board now.state
  exact ⟨n,out,run',sail,⟨now.board.of_system regs,view,same⟩,regs⟩

#print axioms Program.lift
#print axioms installed
#print axioms walk

end Crypto.Kzg.VerifyImpl.RISCV64.Stages.ProductP
