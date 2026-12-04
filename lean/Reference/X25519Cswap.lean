import Init.Data.BitVec.Basic

namespace Crypto.Reference

/-- The four little-endian words of a 32-byte field element. The representation
does not normalize the field element before or after a conditional swap. -/
abbrev X25519FieldWords := Fin 4 → BitVec 64

/-- Conditional swap in the Montgomery ladder, RFC 7748 section 5. -/
def x25519Cswap (swap : Bool) (left right : X25519FieldWords) :
    X25519FieldWords × X25519FieldWords :=
  if swap then (right, left) else (left, right)

end Crypto.Reference
