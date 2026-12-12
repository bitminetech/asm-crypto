import Proofs.Ed25519PublicKey.RISCV64QualifiedSail
import Proofs.Poly1305.RISCV64AeadSailSchedule

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (Access Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Baseline

structure Environment (sc : BorrowScope) where
  schedule : MemorySchedule sc.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess sc (event tick state)

def Contained.environment {child parent : BorrowScope} (inside : Contained child parent)
    (env : Environment parent) (offset : Nat) : Environment child where
  schedule := ⟨fun tick cpu => env.schedule.advance (offset + tick) cpu,
    fun tick cpu p held => env.schedule.preserves (offset + tick) cpu p (inside.1 p held)⟩
  event tick s := env.event (offset + tick) s
  permitted tick s := by
    have rule := env.permitted (offset + tick) s
    exact ⟨fun p owned => rule.1 p (inside.2 p owned), fun p held => rule.2.1 p (inside.1 p held),
      fun p held => rule.2.2.1 p (inside.1 p held), fun p held => rule.2.2.2 p (inside.1 p held)⟩

theorem Contained.access {child parent : BorrowScope} (inside : Contained child parent)
    {e : AccessEvent} (owned : CallAccess child e) : CallAccess parent e :=
  ⟨fun p hit => inside.1 p (owned.1 p hit), fun p hit => inside.2 p (owned.2.1 p hit), owned.2.2⟩

abbrev Run {sc : BorrowScope} (env : Environment sc) :=
  OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule

theorem Contained.embed {child parent : BorrowScope} (inside : Contained child parent)
    (env : Environment parent) (offset : Nat) {tick m s events next out}
    (ran : Run (inside.environment env offset) tick m s events next out) :
    Run env (offset + tick) m s events next out := by
  induction ran with
  | nil => exact .nil _ _ _
  | cons parsed projection step rest ih =>
    exact .cons parsed projection step (by simpa only [Nat.add_assoc] using ih)

theorem liftBorrowedTrace {P Q : Addr → Prop} (inside : ∀ p, P p → Q p)
    {s events out} (trace : BorrowedSailTrace P s events out) : BorrowedSailTrace Q s events out := by
  induction trace with
  | nil => exact .nil _
  | step op rest ih =>
    exact .step ⟨fun j bound => inside _ (op.code j bound), op.fetch, op.decoded, op.permitted,
      fun a present p atByte => inside _ (op.within a present p atByte), op.valid⟩ ih

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
