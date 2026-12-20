import Proofs.KzgVerifyBlobKzgProof.Answer

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Baseline (Address BorrowScope)
open Crypto.BlsMillerLoop (Stack Unchanged)

def owned (l : Layout) (v : Input) (k : Stack) (p : Address) :=
  (l.scratch v).Contains p ∨ l.out.Contains p ∨ k.full.Contains p

structure Protection (l : Layout) (v : Input) (k : Stack) (sc : BorrowScope) : Prop where
  inputs : ∀ i p, (l.source i).Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ owned l v k p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p

structure Post (l : Layout) (v : Input) (k : Stack) (sc : BorrowScope)
    (m n : Arm64.Memory) (r : Address) : Prop where
  returned : r = status v
  value : r = 0 → ∃ b, EthLib.Cryptography.Kzg.verifyBlobKzgProof v.setup v.blob v.commitment v.proof = .ok b ∧
    n.read64 l.valid = if b then 1 else 0
  rollback : r ≠ 0 → Unchanged m n l.out
  header : Unchanged m n l.header
  small : v.capacity < required → Unchanged m n (l.scratch v)
  frame : ∀ p, sc.protected p → ¬owned l v k p → n.cells p = m.cells p

variable {l : Layout} {k : Stack} {sc : BorrowScope} {m n o : Arm64.Memory} {v : Input} {r : Address}

theorem Protection.publish (p : Protection l v k sc) (valid : Valid l v)
    (value : Answer l v k m n r)
    (same : ∀ q, sc.protected q → n.cells q = o.cells q) : Post l v k sc m o r := by
  have result : Unchanged n o l.out :=
    fun q hit => (same q (.inr ((p.writes q).mpr (.inr (.inl hit))))).symm
  have temp : Unchanged n o (l.scratch v) :=
    fun q hit => (same q (.inr ((p.writes q).mpr (.inl hit)))).symm
  refine ⟨value.returned,?_,fun bad => (value.rollback bad).trans result,
    value.effect.header.trans (fun q h => temp q (valid.header_in q h)),
    fun bad => (value.effect.small bad).trans temp,?_⟩
  · intro ok
    obtain ⟨b,eq,res⟩ := value.success ok
    exact ⟨b,eq,(BlsPairingCheck.keep_word result valid.out).trans res⟩
  · intro q held away
    exact (same q held).symm.trans (value.effect.frame q (fun z => away (.inr (.inr z)))
      (fun z => away (.inl z)) (fun z => away (.inr (.inl z))))

theorem Post.shared (h : Post l v k sc m o r) (p : Protection l v k sc) (q : Address)
    (held : sc.shared q) : o.cells q = m.cells q :=
  h.frame q (.inl held) (mt (p.writes q).mpr (p.distinct q held))

#print axioms Protection.publish
#print axioms Post.shared

end Crypto.Kzg.VerifyBlobKzgProof
