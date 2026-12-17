import Proofs.KzgG1Lincomb.X86AddService
import Proofs.KzgG1Lincomb.X86ADXAddService

set_option autoImplicit false
namespace Crypto.Kzg.G1Lincomb.X86_64.Session
open X86

private def prices (n0 n1 n2 : Nat) := 100 + n0 + n1 + n2
def price := prices (Canonical.cost) (Add.cost) (AddADX.cost)

theorem enough : 100 ≤ price := by
  have h (n0 n1 n2 : Nat) : 100 ≤ prices n0 n1 n2 := by unfold prices;omega
  exact h (Canonical.cost) (Add.cost) (AddADX.cost)

theorem costCanonical : 7 + Canonical.cost ≤ price := by
  have h (n0 n1 n2 : Nat) : 7 + n0 ≤ prices n0 n1 n2 := by unfold prices;omega
  exact h (Canonical.cost) (Add.cost) (AddADX.cost)

theorem costAdd : 7 + Add.cost ≤ price := by
  have h (n0 n1 n2 : Nat) : 7 + n1 ≤ prices n0 n1 n2 := by unfold prices;omega
  exact h (Canonical.cost) (Add.cost) (AddADX.cost)

theorem costAddADX : 7 + AddADX.cost ≤ price := by
  have h (n0 n1 n2 : Nat) : 7 + n2 ≤ prices n0 n1 n2 := by unfold prices;omega
  exact h (Canonical.cost) (Add.cost) (AddADX.cost)

structure Links {w : Session} (a : Family w) : Prop where
  bound : a.cost = price
  linkCanonical : Canonical.Embed a
  linkAdd : Add.Embed a
  linkAddADX : AddADX.Embed a

theorem callees {w : Session} {a : Family w} (l : Links a) {k : Storage w}
    (canon : CanonicalLoaded k) (add : Add.Loaded k)
    (fast : AddADX.Loaded k) (target : ∀ op, canonical (receiver w.adx w.base op) = true) : a.Callees := by
  refine Family.services target k (Canonical.service canon l.linkCanonical (by rw [l.bound];exact costCanonical)) ?_
  intro op g
  cases e : w.adx with
  | false => exact Add.service g e add l.linkAdd (by rw [l.bound];exact costAdd)
  | true => exact AddADX.service g e fast l.linkAddADX (by rw [l.bound];exact costAddADX)

#print axioms callees
end Crypto.Kzg.G1Lincomb.X86_64.Session
