import Proofs.KzgRootsOfUnity.X86Linked

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)

def restrict (grants : Authority) (scope : BorrowScope) : Authority where
  readable p := grants.readable p ∧ scope.protected p
  writable p := grants.writable p ∧ scope.exclusive p
  executable p := grants.executable p ∧ scope.protected p

theorem restrict_scoped (grants : Authority) (scope : BorrowScope) : ScopedAuthority scope (restrict grants scope) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

theorem LinkedReplay.widen {base : Val} {a : Authority} {scope : BorrowScope} {s t : Cpu} {events : List Event}
    (path : LinkedReplay base (restrict a scope) s events t) : LinkedReplay base a s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form rights rest ih =>
    refine .step live fetched form ⟨?_, ?_⟩ ih
    · intro p hit
      have allowed := rights.1 p hit
      exact ⟨allowed.1, allowed.2.1⟩
    · intro access seen p hit
      have allowed := rights.2 access seen p hit
      refine ⟨allowed.1, ?_⟩
      cases h : access.write
      · exact (show (restrict a scope).readable p from by simpa only [h, Bool.false_eq_true, if_false] using allowed.2).1
      · exact (show (restrict a scope).writable p from by simpa only [h, if_true] using allowed.2).1

end Crypto.Kzg.RootsOfUnity.X86_64
