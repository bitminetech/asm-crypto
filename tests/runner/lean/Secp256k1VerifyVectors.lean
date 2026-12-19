import Reference.Secp256k1Verify

open Crypto.Secp256k1.Verify

private def field (bytes : ByteArray) (start n : Nat) : IO (Vector UInt8 n) := do
  let a := (bytes.extract start (start + n)).data
  if h : a.size = n then return ⟨a,h⟩
  throw (IO.userError "short field")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected packed verification records")
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == 897 * 145 do throw (IO.userError s!"wrong byte count {bytes.size}")
  for i in [:897] do
    let start := 145 * i
    let key ← field bytes start 33
    let hash ← field bytes (start + 33) 32
    let sig ← field bytes (start + 65) 64
    let status := EthLib.Base.ByteOrder.ofLE (← field bytes (start + 129) 8)
    let valid := EthLib.Base.ByteOrder.ofLE (← field bytes (start + 137) 8)
    let matchesRecord := match reference key hash sig with
      | none => status == 5
      | some result => status == 0 && valid == result.toNat
    unless matchesRecord do throw (IO.userError s!"EthLib verification mismatch at record {i}")
  IO.println "897 EthLib secp256k1 verification vectors passed"
