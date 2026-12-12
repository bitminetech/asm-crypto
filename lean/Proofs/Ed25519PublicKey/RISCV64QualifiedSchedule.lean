import Proofs.Ed25519PublicKey.RISCV64QualifiedSail
import Proofs.Poly1305.RISCV64AeadSailSchedule
import Proofs.Ed25519FePow.RISCV64FreshAmbient

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (Access Addr CPU MemorySchedule memoryEvent)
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

theorem Run.keepsCell {sc : BorrowScope} {env : Environment sc} {tick m s events next out}
    (ran : Run env tick m s events next out) {p : Addr} (held : sc.protected p)
    (outside : ∀ e ∈ events, ∀ a ∈ e, ¬(memoryEvent a).writes p) :
    out.mem.cells p = s.mem.cells p := by
  let away : BorrowScope := ⟨fun _ => True, (· ≠ p)⟩
  induction ran with
  | nil => rfl
  | @cons tick m next final s out op ast events parsed selected step tail ih =>
    let current := s.write (env.schedule.advance tick s)
    have rights (a : Access) (seen : a ∈ op.accesses current) : CallAccess away (memoryEvent a) := by
      refine ⟨fun q _ => .inl trivial, ?_, ?_⟩
      · intro q write eq
        subst q
        exact outside _ List.mem_cons_self a seen write
      · cases a <;> exact ⟨fun _ h => h, fun _ h => h⟩
    have frame := FePow.RISCV64.native_frame away current op rights p (fun h => h rfl)
    exact (ih (fun e found => outside e (List.mem_cons_of_mem _ found))).trans
      (frame.trans (env.schedule.preserves tick s p held).symm)

theorem Run.keepsPermissions {sc : BorrowScope} {env : Environment sc} {tick m s events next out}
    (ran : Run env tick m s events next out) {p : Addr} (held : sc.protected p) :
    out.mem.perm p = s.mem.perm p := by
  induction ran with
  | nil => rfl
  | @cons tick m next final s out op ast events parsed selected step tail ih =>
    have granted := congrArg (fun c : Option (Option Arm64.Perm × BitVec 8) =>
      match c with | some (some p, _) => some p.rwx | _ => none)
      (env.schedule.preserves tick s p held).symm
    exact ih.trans ((op.permissions _ p).trans granted)

private theorem nativeKeepsReadable (op : NativeOp) (s : CPU) (p : Addr) (n : Nat)
    (before : s.mem.canRead p n = true) : (op.step s).mem.canRead p n = true := by
  cases op with
  | orImmediate => exact before
  | core op =>
    cases op with
    | shiftRight => exact before
    | core op =>
      cases op with
      | core op => exact (Crypto.Poly1305.RISCV64.Op.memory_grants op s p n).2 before
      | branchNonnegative r d =>
        change (if 0 ≤ (s.reg r).toInt then {s with pc := s.pc + d} else s.advance 4).mem.canRead p n = true
        split <;> exact before
      | _ => exact before


theorem Run.keepsReadable {sc : BorrowScope} {env : Environment sc} {tick m s events next out}
    (ran : Run env tick m s events next out) {p : Addr} (held : sc.protected p)
    (read : s.mem.canRead p 1 = true) : out.mem.canRead p 1 = true := by
  induction ran with
  | nil => exact read
  | @cons tick m next final s out op ast events parsed selected step tail ih =>
    have cells : Crypto.ARM64.Imported.CellsOnRange (env.schedule.advance tick s) s.mem p 1 := by
      intro j small
      have zero : j = 0 := by omega
      subst j
      simpa only [BitVec.add_zero] using (env.schedule.preserves tick s p held).symm
    have grants := Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ cells
    exact ih (nativeKeepsReadable op (s.write (env.schedule.advance tick s)) p 1 (grants.trans read))

theorem Run.keepsShared {sc : BorrowScope} {env : Environment sc} {tick m s events next out}
    (ran : Run env tick m s events next out)
    (owner : ∀ e ∈ events, ∀ a ∈ e, CallAccess sc (memoryEvent a))
    (separate : ∀ p, sc.shared p → ¬sc.exclusive p) {p : Addr} (shared : sc.shared p) :
    out.mem.cells p = s.mem.cells p :=
  ran.keepsCell (.inl shared) (fun e seen a present writes => separate p shared
    (owner e seen a present |>.2.1 p writes))

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
