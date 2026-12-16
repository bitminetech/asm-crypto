import Proofs.BlsClearCofactor.X86Sites

namespace Crypto.BlsClearCofactor.X86_64
open Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event ReportedAccess)
open X86

structure Included (small wide : BorrowScope) : Prop where
  held : ∀ p, small.protected p → wide.protected p
  owned : ∀ p, small.exclusive p → wide.exclusive p

def Permits (scope : BorrowScope) (e : List Event) :=
  ∀ event ∈ e, CallAccess scope (ReportedAccess event.1 event.2.1 event.2.2)

variable {small wide : BorrowScope} {a : Authority} {e : List Event}
theorem Included.rights (inc : Included small wide) (h : ScopedAuthority small a) :
    ScopedAuthority wide a :=
  ⟨fun p r => inc.held p (h.read p r),fun p r => inc.owned p (h.write p r),
    fun p r => inc.held p (h.exec p r)⟩

theorem Included.permissions (inc : Included small wide) (h : Permits small e) :
    Permits wide e := by
  intro row hr
  have a := h row hr
  exact ⟨fun p x => inc.held p (a.1 p x),fun p x => inc.owned p (a.2.1 p x),a.2.2⟩

end Crypto.BlsClearCofactor.X86_64
