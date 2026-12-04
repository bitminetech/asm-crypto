import Reference.AES128Sbox

open Crypto.Reference (aes128Sbox)

def main : IO Unit := do
  let input : Vector UInt8 4 := #v[0x00, 0x53, 0x7c, 0xff]
  let expected : Vector UInt8 4 := #v[0x63, 0xed, 0x10, 0x16]
  let index (lane : Fin 64) : Fin 4 := ⟨lane.val % 4, Nat.mod_lt _ (by decide)⟩
  for lane in List.finRange 64 do
    let actual := aes128Sbox (fun i => input.get (index i)) lane
    unless actual == expected.get (index lane) do
      throw (IO.userError s!"AES S-box vector differs in lane {lane.val}")
  IO.println "AES S-box reference vectors passed in all 64 lanes"
