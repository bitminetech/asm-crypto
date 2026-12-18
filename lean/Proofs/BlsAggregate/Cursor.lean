import Proofs.BlsAggregate.SignatureList

set_option autoImplicit false
namespace Crypto.BlsAggregate.Header

open EthLib.Cryptography.Bls (BLSSignature)

variable {m : Arm64.Memory} {h : Header} {i : Nat} {k : BLSSignature} {tail : Signatures}

structure Cursor (h : Header) (m : Arm64.Memory) (i : Nat) (k : BLSSignature) (tail : Signatures) : Prop where
  suffix : (h.signatures m).drop i = k :: tail

theorem Cursor.size (c : Cursor h m i k tail) : h.count = i + (tail.length + 1) := by
  have n := congrArg List.length c.suffix
  rw [List.length_drop,List.length_cons,count_eq] at n
  omega

theorem Cursor.inside (c : Cursor h m i k tail) : i < h.count := by rw [c.size];omega

theorem Cursor.current (c : Cursor h m i k tail) : h.signatureAt m i = k := by
  have lt := c.inside
  have less : i < (h.signatures m).length := by rwa [count_eq]
  have f := congrArg List.head? c.suffix
  rw [List.head?_drop,List.getElem?_eq_getElem less,List.head?_cons] at f
  simpa [signatures] using f

theorem Cursor.read (c : Cursor h m i k tail) (v : h.Valid) {t : Arm64.Memory}
    (same : ∀ p, h.region.Contains p → t.cells p = m.cells p) :
    h.signatureAt t i = k := by
  have q : Cursor h t i k tail := ⟨by rw [v.signatures_eq same,c.suffix]⟩
  exact q.current

theorem Cursor.next {j : BLSSignature} (c : Cursor h m i k (j::tail)) :
    Cursor h m (i+1) j tail := by
  constructor
  rw [← List.drop_drop,c.suffix]
  rfl

theorem Cursor.finished (c : Cursor h m i k tail) (v : h.Valid) :
    h.remaining (i+1) = 0#64 ↔ tail = [] := by
  rw [v.finished,c.size]
  cases tail <;> simp

#print axioms Cursor.size
#print axioms Cursor.inside
#print axioms Cursor.current
#print axioms Cursor.read
#print axioms Cursor.next
#print axioms Cursor.finished

end Crypto.BlsAggregate.Header
