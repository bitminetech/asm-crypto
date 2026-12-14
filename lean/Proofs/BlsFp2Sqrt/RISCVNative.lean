import Proofs.BlsFp2Sqrt.RISCVArguments
import Proofs.BlsFp2Inverse.RISCVInverseSchedule

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay CheckedSailImage SailRun)
open Crypto.BlsFpInverse.RISCV64.Standard (EnclosingSail)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private theorem power_held {base : Addr} (c : Invocation base) :
    BlsFpPow.RISCV64.Standard.CodeHeld (powerAt base) (scope base c.cpu).protected :=
  ⟨image_held c .power, fun i fits => by
    rw [power_product] at *
    exact image_held c .multiply i fits⟩

abbrev UnderScope {base : Addr} (c : Invocation base) (s : CPU) :=
  ScopedPermissions (scope base c.cpu) s.mem

inductive Native {base : Addr} (c : Invocation base) : CPU → List (List Access) → CPU → Prop where
  | empty (s : CPU) : Native c s [] s
  | segment {i : Image} {s t : CPU} {events : List (List Access)}
      (mapping : Mapped base s) (permitted : UnderScope c s)
      (certified : CheckedSailImage (codeBytes i))
      (replayed : Replay (codeBytes i) (codeBase base i) s events t) :
      Native c s events t
  | power {s t : CPU} {events : List (List Access)} (permissions : UnderScope c s)
      (replayed : BlsFpPow.RISCV64.Standard.Native (powerAt base) s events t) : Native c s events t
  | inverse {t : CPU} {events : List (List Access)} (child : BlsFpInverse.RISCV64.Standard.Invocation (inverseAt base))
      (permissions : UnderScope c child.cpu)
      (included : ∀ p, (BlsFpInverse.RISCV64.Standard.scope (inverseAt base) child.cpu).protected p →
        (scope base c.cpu).protected p)
      (replayed : BlsFpInverse.RISCV64.Standard.Native child events t) : Native c child.cpu events t
  | append {s middle t : CPU} {before after : List (List Access)}
      (head : Native c s before middle) (tail : Native c middle after t) : Native c s (before ++ after) t

inductive SailPath {authority : BorrowScope} (env : MemorySchedule authority.protected) (base : Addr) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | empty (tick : Nat) (m : Machine) (s : CPU) : SailPath env base tick m s [] m s
  | segment {tick : Nat} {start final : Machine} {s t : CPU} {trace : List (List Access)}
      (actual : SailRun env tick start s trace final t) : SailPath env base tick start s trace final t
  | power {tick : Nat} {start final : Machine} {s t : CPU} {trace : List (List Access)}
      (actual : BlsFpPow.RISCV64.Standard.SailPath env tick start s trace final t) : SailPath env base tick start s trace final t
  | inverse {tick : Nat} {start final : Machine} {s t : CPU} {trace : List (List Access)}
      (actual : EnclosingSail env (inverseAt base) tick start s trace final t) : SailPath env base tick start s trace final t
  | append {tick : Nat} {start middle final : Machine} {s m t : CPU} {a b : List (List Access)}
      (first : SailPath env base tick start s a middle m)
      (last : SailPath env base (tick + a.length) middle m b final t) :
      SailPath env base tick start s (a ++ b) final t

theorem Native.borrowed {base : Addr} {c : Invocation base} {s t : CPU} {trace : List (List Access)}
    (path : Native c s trace t) :
    ∀ e ∈ trace, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  induction path with
  | empty => simp
  | segment _ permission _ serial => exact serial.borrowed_accesses permission
  | power permission serial => exact serial.borrowed permission
  | inverse _ permission included serial =>
    exact BlsFpInverse.RISCV64.Standard.native_borrowed_enclosing included permission serial
  | append _ _ first last =>
    intro e belongs a access
    exact (List.mem_append.mp belongs).elim
      (fun before => first e before a access) (fun after => last e after a access)

theorem Native.scheduled {base : Addr} {c : Invocation base} {s t : CPU} {trace : List (List Access)}
    (path : Native c s trace t) (env : MemorySchedule (scope base c.cpu).protected)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1)
    (tick : Nat) {m : Machine} {current : CPU} (board : ScalarBoard m) (view : StateAgrees m current)
    (agreement : BorrowAgreement (scope base c.cpu).protected s current) :
    ∃ mFinal out, SailPath env base tick m current trace mFinal out ∧
      StateAgrees mFinal out ∧ SystemRegistersAgree m mFinal ∧
      BorrowAgreement (scope base c.cpu).protected t out := by
  induction path generalizing tick m current with
  | empty => exact ⟨m, current, .empty _ _ _, view, fun _ _ => rfl, agreement⟩
  | segment mapping permission verified serial =>
    obtain ⟨final, out, path, related, stable, borrowed⟩ :=
      realize_segment serial verified mapping permission env tick agreement ram board view
    exact ⟨final, out, .segment path, related, stable, borrowed⟩
  | power permission serial =>
    have rights := serial.borrowed permission
    have held := power_held c
    obtain ⟨out, path, borrowed⟩ := serial.schedule env held rights tick current agreement
    obtain ⟨final, positive, related, stable⟩ := path.to_sail ⟨held, ram⟩ rights board view
    exact ⟨final, out, .power positive, related, stable, borrowed⟩
  | inverse child permission included serial =>
    obtain ⟨final, out, path, related, stable, borrowed⟩ :=
      BlsFpInverse.RISCV64.Standard.enclosing_sail child included permission serial env tick agreement ram board view
    exact ⟨final, out, .inverse path, related, stable, borrowed⟩
  | @append s middle out head tail _ _ ihFirst ihLast =>
    obtain ⟨mMid, actual, first, midState, midStable, midRelated⟩ := ihFirst tick board view agreement
    obtain ⟨mFinal, final, last, lastState, lastStable, lastRelated⟩ :=
      ihLast (tick + head.length) (board.of_system midStable) midState midRelated
    exact ⟨mFinal, final, .append first last, lastState, midStable.trans lastStable, lastRelated⟩

end Crypto.BlsFp2Sqrt.RISCV64
