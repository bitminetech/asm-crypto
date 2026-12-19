import Proofs.BlsCoreVerify.RISCVKeyTrack
import Proofs.BlsCoreVerify.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.RISCV64.Stages
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun)
open Crypto.BlsG2Decode.RISCV64 (Tracked nested)
open Crypto.BlsClearCofactor.RISCV64 (Trace Ambient Included Permits Live)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq)

variable {sc small : BorrowScope} {ctx : Ambient sc} {tick : Nat} {m n : Machine}
  {s a b : CPU} {e : Trace}

noncomputable def keyAfter (small : BorrowScope) (s b : CPU) : CPU := by
  classical
  exact b.write ⟨fun p => if small.exclusive p then b.mem.cells p else s.mem.cells p⟩

theorem key_inside (s b : CPU) (p : Addr) (hit : small.exclusive p) :
    (keyAfter small s b).mem.cells p = b.mem.cells p := by
  simp [keyAfter,CPU.write,hit]

theorem key_outside (s b : CPU) (p : Addr) (miss : ¬small.exclusive p) :
    (keyAfter small s b).mem.cells p = s.mem.cells p := by
  simp [keyAfter,CPU.write,miss]

theorem key_retained (inc : Included small sc)
    (same : BorrowAgreement sc.protected s a)
    (run : NativeRun (nested ctx inc tick).schedule 0 m a e n b) :
    Retained s.mem (keyAfter small s b).mem := by
  constructor
  · funext p
    by_cases w : small.exclusive p
    · have held := inc.protectedAt p (.inr w)
      refine Eq.trans ?_ ((key_perm run p (.inr w)).trans ?_)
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
      exact ((key_tracked run).grants p (.inr w)).2 h
    · have eq : CellsOnRange (keyAfter small s b).mem s.mem p 1 := by
        intro j hj
        have zero : j = 0 := by omega
        simpa [zero] using key_outside s b p w
      rw [canRead_cells_eq _ _ _ _ eq]
      exact h

theorem key_resumed (inc : Included small sc) (before : Live sc m s a)
    (run : BlsKeyValidatePoint.RISCV64.Path small (nested ctx inc tick).schedule 0 m a e n b) :
    Scheduled ctx tick m a (Crypto.BlsFp12Frobenius.RISCV64.nativeEvents e) n b ∧
      Live sc n (keyAfter small s b) b ∧ Allowed sc (Crypto.BlsFp12Frobenius.RISCV64.nativeEvents e) := by
  have tracked : Tracked ctx.schedule tick m a e n b :=
    (key_tracked run.run).shift ctx.schedule tick (fun _ => rfl)
  refine ⟨.native tracked.retirement,⟨before.board.of_system run.system,run.state,⟨rfl,rfl,?_⟩⟩,
    Crypto.BlsFp12Frobenius.RISCV64.nativeRights (inc.permissions run.owned)⟩
  intro p hp
  by_cases w : small.exclusive p
  · exact key_inside s b p w
  · exact (key_outside s b p w).trans ((before.agree.memory p hp).trans
      (tracked.local_frame (inner := small) run.owned p hp w).symm)

#print axioms key_inside
#print axioms key_outside
#print axioms key_retained
#print axioms key_resumed

end Crypto.BlsCoreVerify.RISCV64.Stages
