import Proofs.KzgVerifyCellKzgProofBatch.RISCVRebasePoint

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.KzgValidateG1.RISCV64 (WrapperRun ScheduledStep Execution Event)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient)
variable {P Q : Addr → Prop} {env : MemorySchedule P} {actual : MemorySchedule Q}
  {tick i : Nat} {m n f k : Machine} {s t u x y : CPU}

open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_reads)
open Crypto.Kzg.VerifyKzgProof.RISCV64.Point (exec_perm exec_reads)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq)
open Crypto.KzgValidateG1.RISCV64 (scopeAt CheckedRun)
open Crypto.BlsG2Uncompress.RISCV64 (Stable)

theorem stable {base : Addr} {es : List Event}
    {schedule : MemorySchedule (scopeAt base s).protected}
    (site : PointSite base s) (run : CheckedRun base s schedule m es n t) :
    Stable s (keyAfter (scopeAt base s) s t) := by
  constructor
  · funext p
    by_cases w : (scopeAt base s).exclusive p
    · rw [Arm64.Memory.perm,key_inside s t p w]
      exact exec_perm run.run p (.inr w)
    · rw [Arm64.Memory.perm,key_outside s t p w]
      rfl
  · apply key_reads
    intro p h
    by_cases w : (scopeAt base s).exclusive p
    · have right : CellsOnRange (keyAfter (scopeAt base s) s t).mem t.mem p 1 := by
        intro j hj
        have zero : j = 0 := by omega
        simpa [zero] using key_inside s t p w
      rw [canRead_cells_eq _ _ _ _ right]
      exact exec_reads run.run p (.inr w) h
    · have eq : CellsOnRange (keyAfter (scopeAt base s) s t).mem s.mem p 1 := by
        intro j hj
        have zero : j = 0 := by omega
        simpa [zero] using key_outside s t p w
      rw [canRead_cells_eq _ _ _ _ eq]
      exact h
  · intro p ro
    apply key_outside
    intro hit
    have own : s.mem.canWrite p 1 = true := Or.elim hit (site.writeStack p) (site.writeOutput p)
    simp [Arm64.Memory.canWrite,Arm64.Memory.allPerm,ro] at own

#print axioms stable
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
