import Proofs.KzgG1Lincomb.RISCVAddService

set_option autoImplicit false
namespace Crypto.Kzg.G1Lincomb.RISCV64.Session


private def prices (n0 n1 : Nat) := 100 + n0 + n1
def price := prices (Canonical.cost) (Add.cost)

theorem enough : 100 ≤ price := by
  have h (n0 n1 : Nat) : 100 ≤ prices n0 n1 := by unfold prices;omega
  exact h (Canonical.cost) (Add.cost)

theorem costCanonical : 7 + Canonical.cost ≤ price := by
  have h (n0 n1 : Nat) : 7 + n0 ≤ prices n0 n1 := by unfold prices;omega
  exact h (Canonical.cost) (Add.cost)

theorem costAdd : 7 + Add.cost ≤ price := by
  have h (n0 n1 : Nat) : 7 + n1 ≤ prices n0 n1 := by unfold prices;omega
  exact h (Canonical.cost) (Add.cost)

structure Links {w : Session} (a : Family w) : Prop where
  bound : a.cost = price
  linkCanonical : Canonical.Embed a
  linkAdd : Add.Embed a

theorem callees {w : Session} {a : Family w} (l : Links a) {k : Storage w}
    (canon : CanonicalLoaded k) (add : Add.Loaded k) : a.Callees := by
  refine Family.services (Canonical.service canon l.linkCanonical (by rw [l.bound];exact costCanonical)) ?_
  intro op g
  exact Add.service g add l.linkAdd (by rw [l.bound];exact costAdd)

#print axioms callees
end Crypto.Kzg.G1Lincomb.RISCV64.Session
