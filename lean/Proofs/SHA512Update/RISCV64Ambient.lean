import Proofs.SHA512Blocks.RISCV64Ambient
import Proofs.SHA512Update.RISCV64Short

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (ScopedPolyPhase)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase NativeOp nativeInstruction)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)

theorem native_schedule {scope : BorrowScope} {s out : CPU}
    (phase : BorrowedPhase scope.protected s out)
    (env : MemorySchedule scope.protected) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement scope.protected s (view scope actual))
    (machine : Machine) (board : ScalarBoard machine) (initial : StateAgrees machine actual) :
    ∃ events next final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick machine actual events next final ∧ StateAgrees next final ∧
      BorrowAgreement scope.protected out (view scope final) ∧ SystemRegistersAgree machine next ∧
      (∀ p, scope.shared p → ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨events, steps⟩ := phase
  obtain ⟨next, final, schedule, state, resumed, system, shared⟩ :=
    steps.scheduleAmbient env tick actual same machine board initial
  exact ⟨events, next, final, schedule, state, resumed, system, shared⟩

theorem poly_schedule {scope : BorrowScope} {s out : CPU}
    (phase : ScopedPolyPhase scope s out) (permissions : ScopedPermissions scope s.mem)
    (env : MemorySchedule scope.protected) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement scope.protected s (view scope actual))
    (machine : Machine) (board : ScalarBoard machine) (initial : StateAgrees machine actual) :
    ∃ events next final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick machine actual events next final ∧ StateAgrees next final ∧
      BorrowAgreement scope.protected out (view scope final) ∧ SystemRegistersAgree machine next ∧
      (∀ p, scope.shared p → ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p) := native_schedule (BorrowedPhase.fromPoly (phase permissions)) env tick actual same machine board initial

end Crypto.SHA512Update.RISCV64
