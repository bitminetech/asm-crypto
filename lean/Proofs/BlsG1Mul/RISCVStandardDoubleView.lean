import Proofs.BlsG1Mul.RISCVStandardChildView
import Proofs.BlsG1Double.RISCVStandardSerial

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register view_pc)
open Crypto.BlsG1Double (readPoint pointValue)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem point_view (sc : BorrowScope) (m : Arm64.Memory) (p : BitVec 64) :
    readPoint (Crypto.BlsFp6Mul.RISCV64.restrictMem sc m) p = readPoint m p := by
  simp [readPoint, Crypto.BlsFpNeg.ARM64.readWords, Crypto.BlsFp6Mul.RISCV64.restricted_read64]

theorem point_value_view (sc : BorrowScope) (m : Arm64.Memory) (p : BitVec 64) :
    pointValue (Crypto.BlsFp6Mul.RISCV64.restrictMem sc m) p = pointValue m p := by
  rw [Crypto.BlsG1Double.point_value, point_view, ← Crypto.BlsG1Double.point_value]

theorem double_value_restored {base : BitVec 64} (actual out small : CPU)
    (c : Crypto.BlsG1Double.Standard.RISCV64.Invocation base)
    (sc : BorrowScope) (seen : c.cpu = view sc actual)
    (same : small = view sc out)
    (result : Crypto.BlsG1Double.Standard.RISCV64.SerialResult c small) :
    pointValue out.mem (Crypto.BlsG1Double.Standard.RISCV64.layout actual).destination =
      Crypto.BlsG1Double.reference (readPoint actual.mem (Crypto.BlsG1Double.Standard.RISCV64.layout actual).source) := by
  have value := result.value
  rw [seen, same] at value
  simpa only [Crypto.BlsG1Double.Standard.RISCV64.layout, view_register, view_mem,
    point_view, point_value_view] using value

theorem double_child {base : BitVec 64} (entry actual : CPU)
    (c : Crypto.BlsG1Double.Standard.RISCV64.Invocation base)
    (sc : BorrowScope) (seen : c.cpu = view sc actual)
    (placement : c.cpu.pc = doubleBase entry.pc) :
    ∃ out events, Crypto.RISCV64.Linked.Replay (imagesAt entry) actual events out ∧
      pointValue out.mem (Crypto.BlsG1Double.Standard.RISCV64.layout actual).destination =
        Crypto.BlsG1Double.reference (readPoint actual.mem (Crypto.BlsG1Double.Standard.RISCV64.layout actual).source) ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts actual out ∧ out.reg 10#5 = 0#64 ∧
      (∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p) := by
  obtain ⟨small,events,path,_,result⟩ := Crypto.BlsG1Double.Standard.RISCV64.serial c
  obtain ⟨out,restored,same,frame⟩ := restore_double_path path actual seen
  have caller := result.caller
  have status := result.status
  rw [seen, same] at caller
  rw [same] at status
  have callerActual : Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts actual out :=
    ⟨by simpa only [view_pc, view_register] using caller.pc,
     by simpa only [view_register] using caller.sp,
     fun i => by simpa only [view_register] using caller.saved i⟩
  have statusActual : out.reg 10#5 = 0#64 := by simpa only [view_register] using status
  exact ⟨out, events, embed_double placement restored, double_value_restored actual out small c sc seen same result,
    callerActual, statusActual, frame⟩

#print axioms double_child
end Crypto.BlsG1Mul.Standard.RISCV64
