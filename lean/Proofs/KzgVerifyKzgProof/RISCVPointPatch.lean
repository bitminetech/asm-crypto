import Proofs.KzgVerifyKzgProof.RISCVPointTrack

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Point

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.KzgValidateG1.RISCV64
open Crypto.BlsKeyValidatePoint.RISCV64 (restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin_run)
open Crypto.BlsCoreVerify.RISCV64.Stages (key_perm key_tracked key_reads keyAfter key_inside key_outside Log Allowed)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq)

variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick offset : Nat} {m n : Machine}
  {s t a b : CPU} {es : List Event} {sc small : BorrowScope} {ctx : Ambient sc}

theorem retained (inc : Included small sc)
    (same : BorrowAgreement sc.protected s a)
    (run : Execution (nested ctx inc tick).schedule 0 m a es n b) :
    Retained s.mem (keyAfter small s b).mem := by
  constructor
  · funext p
    by_cases w : small.exclusive p
    · have held := inc.protectedAt p (.inr w)
      refine Eq.trans ?_ ((exec_perm run p (.inr w)).trans ?_)
      · rw [Arm64.Memory.perm,Arm64.Memory.perm,key_inside s b p w]
      · rw [Arm64.Memory.perm,Arm64.Memory.perm,same.memory p held]
    · rw [Arm64.Memory.perm,Arm64.Memory.perm,key_outside s b p w]
  · apply key_reads
    intro p h
    by_cases w : small.exclusive p
    · have left : CellsOnRange s.mem a.mem p 1 := by
        intro j hj
        have zero : j = 0 := by omega
        simpa [zero] using same.memory p (inc.protectedAt p (.inr w))
      have right : CellsOnRange (keyAfter small s b).mem b.mem p 1 := by
        intro j hj
        have zero : j = 0 := by omega
        simpa [zero] using key_inside s b p w
      rw [canRead_cells_eq _ _ _ _ right]
      rw [canRead_cells_eq _ _ _ _ left] at h
      exact exec_reads run p (.inr w) h
    · have eq : CellsOnRange (keyAfter small s b).mem s.mem p 1 := by
        intro j hj
        have zero : j = 0 := by omega
        simpa [zero] using key_outside s b p w
      rw [canRead_cells_eq _ _ _ _ eq]
      exact h


theorem resumed {base : Addr}
    (inc : Included (scopeAt base a) sc) (before : Live sc m s a)
    (run : CheckedRun base a (nested ctx inc tick).schedule m es n b) :
    Execution ctx.schedule tick m a es n b ∧
      Live sc n (keyAfter (scopeAt base a) s b) b ∧ Allowed sc (es.map row) := by
  have path := execution_shift (env := ctx.schedule) (offset := tick)
    (incl := inc.protectedAt) (tick := 0) run.run
  refine ⟨path,⟨before.board.of_system run.system,run.state,⟨rfl,rfl,?_⟩⟩,allowed inc run.owned⟩
  intro p hp
  by_cases w : (scopeAt base a).exclusive p
  · exact key_inside s b p w
  · exact (key_outside s b p w).trans ((before.agree.memory p hp).trans
      (path.frame p hp (fun e he x hx writes => w ((run.owned e he x hx).2.1 p writes))).symm)

#print axioms retained
#print axioms resumed

end Crypto.Kzg.VerifyKzgProof.RISCV64.Point
