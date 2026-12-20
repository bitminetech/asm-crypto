import Proofs.KzgVerifyImpl.PairAccess
import Proofs.KzgVerifyImpl.Decision
import Proofs.KzgVerifyImpl.Frame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Baseline (Address BorrowScope)
open Crypto.BlsMillerLoop (Stack)

structure Protection (l : Layout) (k : Stack) (sc : BorrowScope) : Prop where
  setupHeld : ∀ p, l.key.Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ owned l k p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p

structure Post (l : Layout) (k : Stack) (arg : Input) (sc : BorrowScope) (m n : Arm64.Memory) : Prop where
  value : Result l n arg
  ethlib : n.read64 l.valid =
    if EthLib.Cryptography.Kzg.verifyKzgProofWith arg.setup arg.commitment arg.z arg.y arg.proof then 1 else 0
  frame : ∀ p, sc.protected p → ¬owned l k p → n.cells p = m.cells p

variable {l : Layout} {k : Stack} {sc : BorrowScope} {m n o : Arm64.Memory} {arg : Input}

theorem Protection.publish (p : Protection l k sc) (v : l.Valid)
    (value : Result l n arg) (h : Effect l k m n)
    (same : ∀ q, sc.protected q → n.cells q = o.cells q) : Post l k arg sc m o := by
  have res := value.keep v (n := o) (fun q hit => (same q (.inr ((p.writes q).mpr (.inr (.inl hit))))).symm)
  refine ⟨res,res,?_⟩
  intro q held away
  exact (same q held).symm.trans (h.frame q (fun z => away (.inl z))
    (fun z => away (.inr (.inl z))) (fun z => away (.inr (.inr z))))

theorem Post.shared (r : Post l k arg sc m o) (p : Protection l k sc) (q : Address)
    (h : sc.shared q) : o.cells q = m.cells q :=
  r.frame q (.inl h) (mt (p.writes q).mpr (p.distinct q h))

#print axioms Protection.publish
#print axioms Post.shared

end Crypto.Kzg.VerifyImpl
