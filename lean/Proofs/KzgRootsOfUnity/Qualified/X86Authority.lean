import Proofs.KzgRootsOfUnity.Qualified.X86Linked

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)

def restrict (grants : Authority) (scope : BorrowScope) : Authority where
  readable p := grants.readable p ∧ scope.protected p
  writable p := grants.writable p ∧ scope.exclusive p
  executable p := grants.executable p ∧ scope.shared p

theorem restrict_scoped (grants : Authority) (scope : BorrowScope) : ScopedAuthority scope (restrict grants scope) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl h.2⟩

private theorem widen_grants {a : Authority} {borrow : BorrowScope} {s : Cpu} {i : Instr}
    {data : List Crypto.ARM64.Imported.DataAccess}
    (rights : PermittedAccesses (restrict a borrow) s i data) : PermittedAccesses a s i data := by
  refine ⟨?_, ?_⟩
  · intro p hit
    have allowed := rights.1 p hit
    exact ⟨allowed.1, allowed.2.1⟩
  · intro access seen p hit
    have allowed := rights.2 access seen p hit
    refine ⟨allowed.1, ?_⟩
    cases h : access.write
    · exact (show (restrict a borrow).readable p from by simpa only [h, Bool.false_eq_true, if_false] using allowed.2).1
    · exact (show (restrict a borrow).writable p from by simpa only [h, if_true] using allowed.2).1



theorem LinkedReplay.widen {base : Val} {a : Authority} {borrow : BorrowScope} {s t : Cpu} {events : List Event}
    (path : LinkedReplay base (restrict a borrow) s events t) : LinkedReplay base a s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form rights _ ih => exact .step live fetched form (widen_grants rights) ih

theorem LinkedSchedule.widen {base : Val} {a : Authority} {borrow : BorrowScope} {env : Environment borrow}
    {tick : Nat} {s t : Cpu} {events : List Event} (path : LinkedSchedule base (restrict a borrow) env tick s events t) :
    LinkedSchedule base a env tick s events t := by
  induction path with
  | nil => exact .nil _ _
  | step live fetched form rights _ ih => exact .step live fetched form (widen_grants rights) ih

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
