import Reference.X25519Cswap

open Crypto.Reference (x25519Cswap X25519FieldWords)

def main : IO Unit := do
  let left : X25519FieldWords := (#v[0#64, 1#64, 0x0123456789abcdef#64, 0xffffffffffffffff#64]).get
  let right : X25519FieldWords := (#v[0xff00ff00ff00ff00#64, 0#64, 0x8000000000000000#64, 9#64]).get
  for swap in [false, true] do
    let result := x25519Cswap swap left right
    for i in List.finRange 4 do
      unless result.1 i == (if swap then right i else left i) &&
          result.2 i == (if swap then left i else right i) do
        throw (IO.userError s!"X25519 conditional-swap vector differs at limb {i.val}")
  IO.println "X25519 conditional-swap reference vectors passed for both masks"
