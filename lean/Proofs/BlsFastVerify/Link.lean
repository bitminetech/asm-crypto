import Proofs.BlsFastVerify.Answer

set_option autoImplicit false
namespace Crypto.BlsFastVerify

open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls.Signatures (DST)
variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n : Arm64.Memory}

theorem Trail.call_link (h : Space l k msg dst) (room : 192 ≤ k.own) (access : Retained m n)
    (f : ∀ p, ¬k.returnSlot.Contains p → n.cells p = m.cells p) :
    Trail l k m n ∧ Unchanged m n l.work ∧ Unchanged m n l.out ∧ Unchanged m n k.localFrame := by
  refine ⟨⟨⟨access,fun p _ _ st => f p (fun x => st (Stack.link_in h.room p x))⟩,?_⟩,?_,?_,?_⟩
  · exact fun p hit => f p (fun x => Stack.link_local h.room p ⟨x,saved_local h.room room p hit⟩)
  · exact fun p hit => f p (fun x => h.work p ⟨Stack.link_in h.room p x,hit⟩)
  · exact fun p hit => f p (fun x => h.out p ⟨Stack.link_in h.room p x,hit⟩)
  · exact fun p hit => f p (fun x => Stack.link_local h.room p ⟨x,hit⟩)

#print axioms Trail.call_link

end Crypto.BlsFastVerify
