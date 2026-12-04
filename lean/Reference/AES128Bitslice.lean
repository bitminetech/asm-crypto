namespace Crypto.Reference

/-- Eight consecutive little-endian words in the 64-byte state window. -/
abbrev AES128BitsliceState := Fin 8 → BitVec 64

/-- Store bit k of input byte b in bit b of plane k. The inverse reads that bit
    from plane k and puts it back into byte b. Words group every eight bytes. -/
def aes128Bitslice (inverse : Bool) (input : AES128BitsliceState) : AES128BitsliceState :=
  fun word => (BitVec.ofBoolListLE (List.ofFn fun bit : Fin 64 =>
    if inverse then
      (input (Fin.ofNat 8 (bit.val % 8))).getLsbD (8 * word.val + bit.val / 8)
    else
      (input (Fin.ofNat 8 (bit.val / 8))).getLsbD (8 * (bit.val % 8) + word.val))).setWidth 64

end Crypto.Reference
