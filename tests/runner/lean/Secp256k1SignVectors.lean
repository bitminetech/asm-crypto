import Reference.Secp256k1Sign

open Crypto.Secp256k1.Sign

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected packed signing records")
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == 161 * 136 do throw (IO.userError s!"wrong byte count {bytes.size}")
  for i in [:161] do
    let start := 136 * i
    let key := (bytes.extract start (start + 32)).data
    let hash := (bytes.extract (start + 32) (start + 64)).data
    let key32 : Vector UInt8 32 ← if h : key.size = 32 then pure ⟨key,h⟩ else throw (IO.userError "short key")
    let hash32 : Vector UInt8 32 ← if h : hash.size = 32 then pure ⟨hash,h⟩ else throw (IO.userError "short hash")
    let result := reference key32 hash32
    let status := EthLib.Base.ByteOrder.ofBE (bytes.extract (start + 64) (start + 72)).data.toList.reverse
    let expected := bytes.extract (start + 72) (start + 136)
    unless result.status == status && result.output == (if status == 0 then some expected else none) do
      throw (IO.userError s!"EthLib signing mismatch at record {i}")
  IO.println "161 EthLib secp256k1 signing vectors passed"
