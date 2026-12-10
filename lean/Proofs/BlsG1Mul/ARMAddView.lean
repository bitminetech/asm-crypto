import Proofs.BlsG1Mul.ARMChildren
import Proofs.BlsG1Mul.ARMDoubleView

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp12Mul.ARM64 (view view_sp view_reg)

theorem add_scope_view (base : BitVec 64) (sc : BorrowScope) (s : State) :
    Crypto.BlsG1Add.ARM64.scopeAt base (view sc s) = Crypto.BlsG1Add.ARM64.scopeAt base s := by
  simp [Crypto.BlsG1Add.ARM64.scopeAt, Crypto.BlsG1Add.ARM64.layout,
    Crypto.BlsG1Add.ARM64.stackRegion, Crypto.BlsG1Add.source]

theorem add_view_permissions (base : BitVec 64) (s : State) :
    Crypto.HMACSHA256.ARM64.ScopedPermissions
      (Crypto.BlsG1Add.ARM64.scopeAt base (view (Crypto.BlsG1Add.ARM64.scopeAt base s) s))
      (view (Crypto.BlsG1Add.ARM64.scopeAt base s) s).mem := by
  rw [add_scope_view, Crypto.BlsFp12Mul.ARM64.view_mem]
  exact Crypto.BlsFp12Mul.ARM64.view_scoped _ _

theorem add_actual_value {base : BitVec 64} (actual out small : State)
    (c : Crypto.BlsG1Add.ARM64.Invocation (addBase base))
    (seen : c.cpu = view (Crypto.BlsG1Add.ARM64.scopeAt (addBase base) actual) actual)
    (same : small = view (Crypto.BlsG1Add.ARM64.scopeAt (addBase base) actual) out)
    (result : Crypto.BlsG1Add.ARM64.SerialResult c small) :
    Crypto.BlsG1Double.pointValue out.mem (Crypto.BlsG1Add.ARM64.layout actual).destination =
      Crypto.BlsG1Add.reference (Crypto.BlsG1Add.ARM64.firstPoint actual)
        (Crypto.BlsG1Add.ARM64.secondPoint actual) := by
  have value := result.value
  rw [seen, same] at value
  simpa only [Crypto.BlsG1Add.ARM64.layout, Crypto.BlsG1Add.ARM64.firstPoint,
    Crypto.BlsG1Add.ARM64.secondPoint, view_reg, view_sp, Crypto.BlsFp12Mul.ARM64.view_mem,
    double_readPoint_view, double_pointValue_view] using value

theorem add_view_serial {base : BitVec 64} (actual : State)
    (c : Crypto.BlsG1Add.ARM64.Invocation (addBase base))
    (seen : c.cpu = view (Crypto.BlsG1Add.ARM64.scopeAt (addBase base) actual) actual) :
    ∃ out small events, LinkedExecution base actual events out ∧
      small = view (Crypto.BlsG1Add.ARM64.scopeAt (addBase base) actual) out ∧
      Crypto.BlsG1Add.ARM64.SerialTranscript (addBase base) c.cpu small events ∧
      Crypto.BlsG1Add.ARM64.SerialResult c small ∧
      ∀ p, ¬(Crypto.BlsG1Add.ARM64.scopeAt (addBase base) actual).exclusive p →
        out.mem.cells p = actual.mem.cells p := by
  obtain ⟨small, events, path, transcript, result⟩ := add_serial c
  obtain ⟨out, walk, same, frame⟩ := restore_path path actual seen
  exact ⟨out, small, events, walk, same, transcript, result, frame⟩

#print axioms add_scope_view
#print axioms add_view_permissions
#print axioms add_actual_value
#print axioms add_view_serial
end Crypto.BlsG1Mul.ARM64
