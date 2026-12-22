module
public import EthLib.Cryptography.Secp256k1.Montgomery
import all EthLib.Cryptography.Secp256k1.Montgomery

/-! The upstream proof imports private facts about the Montgomery columns.
Expose only these lemmas to the Lean 4.29 port. -/

@[expose] public section
namespace EthLib.Cryptography.Secp256k1.Montgomery
open EthLib.Cryptography.Word64

theorem product_value (a b : UInt64) :
    (wordProduct a b).lo.toNat + wordRadix * (wordProduct a b).hi.toNat = a.toNat * b.toNat :=
  wordProduct_value a b

theorem ProductColumn.column_spec (c : ProductColumn) (a b : UInt64)
    (hb : c.hi.toNat < 16) :
    (c.add (wordProduct a b)).val = c.val + a.toNat * b.toNat ∧
      (c.add (wordProduct a b)).hi.toNat ≤ c.hi.toNat + 2 :=
  ProductColumn.product_spec c a b hb

theorem borrow_eq (a b borrow : UInt64) (h : borrow.toNat ≤ 1) :
    subtractBorrow a b borrow = (minus a b borrow).hi :=
  subtractBorrow_eq a b borrow h

theorem ProductColumn.column_next (c : ProductColumn) :
    c.val = c.lo.toNat + wordRadix * c.next.val := c.next_spec

end EthLib.Cryptography.Secp256k1.Montgomery
