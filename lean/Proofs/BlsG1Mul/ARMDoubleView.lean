import Proofs.BlsG1Mul.ARMView
import Proofs.BlsG1Double.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp12Mul.ARM64 (view view_sp view_reg)

theorem double_scope_view (base : BitVec 64) (sc : BorrowScope) (s : State) :
    Crypto.BlsG1Double.ARM64.scopeAt base (view sc s) = Crypto.BlsG1Double.ARM64.scopeAt base s := by
  simp [Crypto.BlsG1Double.ARM64.scopeAt, Crypto.BlsG1Double.ARM64.layout,
    Crypto.BlsG1Double.ARM64.stackRegion]

theorem double_view_permissions (base : BitVec 64) (s : State) :
    Crypto.HMACSHA256.ARM64.ScopedPermissions
      (Crypto.BlsG1Double.ARM64.scopeAt base
        (view (Crypto.BlsG1Double.ARM64.scopeAt base s) s))
      (view (Crypto.BlsG1Double.ARM64.scopeAt base s) s).mem := by
  rw [double_scope_view, Crypto.BlsFp12Mul.ARM64.view_mem]
  exact Crypto.BlsFp12Mul.ARM64.view_scoped _ _

theorem double_readPoint_view (sc : BorrowScope) (m : Memory) (p : BitVec 64) :
    Crypto.BlsG1Double.readPoint (Crypto.BlsFp6Mul.RISCV64.restrictMem sc m) p =
      Crypto.BlsG1Double.readPoint m p := by
  simp [Crypto.BlsG1Double.readPoint, Crypto.BlsFpNeg.ARM64.readWords,
    Crypto.BlsFp6Mul.RISCV64.restricted_read64]

theorem double_pointValue_view (sc : BorrowScope) (m : Memory) (p : BitVec 64) :
    Crypto.BlsG1Double.pointValue (Crypto.BlsFp6Mul.RISCV64.restrictMem sc m) p =
      Crypto.BlsG1Double.pointValue m p := by
  rw [Crypto.BlsG1Double.point_value, double_readPoint_view, ← Crypto.BlsG1Double.point_value]

theorem double_actual_value {base : BitVec 64} (actual out small : State)
    (c : Crypto.BlsG1Double.ARM64.Invocation (doubleBase base))
    (seen : c.cpu = view (Crypto.BlsG1Double.ARM64.scopeAt (doubleBase base) actual) actual)
    (same : small = view (Crypto.BlsG1Double.ARM64.scopeAt (doubleBase base) actual) out)
    (result : Crypto.BlsG1Double.ARM64.SerialResult c small) :
    Crypto.BlsG1Double.pointValue out.mem (Crypto.BlsG1Double.ARM64.layout actual).destination =
      Crypto.BlsG1Double.reference
        (Crypto.BlsG1Double.readPoint actual.mem (Crypto.BlsG1Double.ARM64.layout actual).source) := by
  have value := result.value
  rw [seen, same] at value
  simpa only [Crypto.BlsG1Double.ARM64.layout, view_reg, view_sp,
    Crypto.BlsFp12Mul.ARM64.view_mem, double_readPoint_view, double_pointValue_view] using value

theorem restore_child_return (sc : BorrowScope) (actual out smallIn smallOut : State)
    (before : smallIn = view sc actual) (after : smallOut = view sc out)
    (facts : Crypto.BlsG1Double.ARM64.ReturnFacts smallIn smallOut) :
    Crypto.BlsG1Double.ARM64.ReturnFacts actual out := by
  rw [before, after] at facts
  constructor
  · simpa only [Crypto.BlsFp12Mul.ARM64.view_pc, view_reg] using facts.returns
  · simpa only [view_sp] using facts.stack
  · simpa only [Crypto.BlsFp12Mul.ARM64.view_live] using facts.live
  · intro i
    simpa only [view_reg] using facts.saved i

theorem double_view_serial {base : BitVec 64} (actual : State)
    (c : Crypto.BlsG1Double.ARM64.Invocation (doubleBase base))
    (seen : c.cpu = view (Crypto.BlsG1Double.ARM64.scopeAt (doubleBase base) actual) actual) :
    ∃ out small events, LinkedExecution base actual events out ∧
      small = view (Crypto.BlsG1Double.ARM64.scopeAt (doubleBase base) actual) out ∧
      Crypto.BlsG1Double.ARM64.Transcript (doubleBase base) c.cpu small events ∧
      Crypto.BlsG1Double.ARM64.SerialResult c small ∧
      ∀ p, ¬(Crypto.BlsG1Double.ARM64.scopeAt (doubleBase base) actual).exclusive p →
        out.mem.cells p = actual.mem.cells p := by
  obtain ⟨small, events, path, transcript, result⟩ := Crypto.BlsG1Double.ARM64.serial c
  obtain ⟨out, walk, same, frame⟩ := restore_path (embed_double path) actual seen
  exact ⟨out, small, events, walk, same, transcript, result, frame⟩

#print axioms restore_child_return
#print axioms double_actual_value
#print axioms double_view_permissions
#print axioms double_scope_view
#print axioms double_view_serial
end Crypto.BlsG1Mul.ARM64
