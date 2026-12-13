import Proofs.BlsFp2Inverse.RISCVInverseSchedule
import Proofs.BlsFp2Inverse.RISCVInverseCall

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay CheckedSailImage SailRun)
open Crypto.BlsFpInverse.RISCV64.Standard (EnclosingSail)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

set_option maxRecDepth 16000

inductive Native {base : Addr} (c : Invocation base) :
    CPU → List (List Access) → CPU → Prop where
  | empty (s : CPU) : Native c s [] s
  | segment {i : Image} {s t : CPU} {trace : List (List Access)}
      (ctx : Context c s) (certified : CheckedSailImage (codeBytes i))
      (path : Replay (codeBytes i) (codeBase base i) s trace t) : Native c s trace t
  | inverse {s t : CPU} {trace : List (List Access)} (ctx : Context c s) (here : InverseAt c s)
      (path : Crypto.BlsFpInverse.RISCV64.Standard.Native (inverseInvocation c s here ctx) trace t) :
      Native c s trace t
  | append {s m t : CPU} {a b : List (List Access)} (first : Native c s a m) (last : Native c m b t) :
      Native c s (a ++ b) t

inductive SailPath {authority : BorrowScope} (env : MemorySchedule authority.protected) (base : Addr) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | empty (tick : Nat) (m : Machine) (s : CPU) : SailPath env base tick m s [] m s
  | segment {tick : Nat} {start final : Machine} {s t : CPU} {trace : List (List Access)}
      (actual : SailRun env tick start s trace final t) : SailPath env base tick start s trace final t
  | inverse {tick : Nat} {start final : Machine} {s t : CPU} {trace : List (List Access)}
      (actual : EnclosingSail env (inverseAt base) tick start s trace final t) : SailPath env base tick start s trace final t
  | append {tick : Nat} {start middle final : Machine} {s m t : CPU} {a b : List (List Access)}
      (first : SailPath env base tick start s a middle m)
      (last : SailPath env base (tick + a.length) middle m b final t) :
      SailPath env base tick start s (a ++ b) final t

theorem Native.borrowed {base : Addr} {c : Invocation base} {s t : CPU} {trace : List (List Access)}
    (path : Native c s trace t) :
    ∀ e ∈ trace, ∀ a ∈ e, CallAccess c.ambient (memoryEvent a) := by
  induction path with
  | empty => simp
  | segment ctx _ path => exact path.borrowed_accesses (c.permissions.preserved ctx.permissions)
  | inverse ctx here path =>
    exact Crypto.BlsFpInverse.RISCV64.Standard.native_borrowed_enclosing (fun p held => c.ambientIncludes p (inverse_held here p held))
      (c.permissions.preserved ctx.permissions) path
  | append _ _ first last =>
    intro e belongs a access
    exact (List.mem_append.mp belongs).elim
      (fun firstHit => first e firstHit a access) (fun suffix => last e suffix a access)

theorem Native.scheduled {base : Addr} {c : Invocation base} {s t : CPU} {trace : List (List Access)}
    (path : Native c s trace t) (env : MemorySchedule c.ambient.protected)
    (ram : ∀ p, c.ambient.protected p → RAMWindow p 1)
    (tick : Nat) {m : Machine} {current : CPU} (board : ScalarBoard m) (view : StateAgrees m current)
    (agreement : BorrowAgreement c.ambient.protected s current) :
    ∃ mFinal out, SailPath env base tick m current trace mFinal out ∧
      StateAgrees mFinal out ∧ SystemRegistersAgree m mFinal ∧
      BorrowAgreement c.ambient.protected t out := by
  induction path generalizing tick m current with
  | empty => exact ⟨m, current, .empty _ _ _, view, fun _ _ => rfl, agreement⟩
  | segment ctx verified run =>
    obtain ⟨final, out, path, state, stable, related⟩ := realize_segment run verified ctx.mapped
      (c.permissions.preserved ctx.permissions) env tick agreement ram board view
    exact ⟨final, out, .segment path, state, stable, related⟩
  | inverse ctx here run =>
    obtain ⟨final, out, path, state, stable, related⟩ := Crypto.BlsFpInverse.RISCV64.Standard.enclosing_sail
      _ (fun p held => c.ambientIncludes p (inverse_held here p held)) (c.permissions.preserved ctx.permissions) run env tick agreement ram board view
    exact ⟨final, out, .inverse path, state, stable, related⟩
  | @append s middle out head tail _ _ ihFirst ihLast =>
    obtain ⟨mMid, actual, first, midState, midStable, midRelated⟩ := ihFirst tick board view agreement
    obtain ⟨mFinal, final, last, lastState, lastStable, lastRelated⟩ :=
      ihLast (tick + head.length) (board.of_system midStable) midState midRelated
    exact ⟨mFinal, final, .append first last, lastState, midStable.trans lastStable, lastRelated⟩

end Crypto.BlsFp2Inverse.RISCV64
