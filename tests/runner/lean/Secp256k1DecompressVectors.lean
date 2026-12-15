import Reference.Secp256k1Decompress

open Crypto.Secp256k1.Decompress

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected packed vector file")
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == 512 * 98 do throw (IO.userError "wrong record count")
  for i in [:512] do
    let start := 98 * i
    let key := (bytes.extract start (start + 33)).data
    let key33 : Vector UInt8 33 ← if h : key.size = 33 then pure ⟨key, h⟩ else throw (IO.userError "short key")
    let result := reference key33
    let valid := match result with
      | none => bytes[start + 33]! == 5
      | some out => bytes[start + 33]! == 0 && ByteArray.mk out.toArray == bytes.extract (start + 34) (start + 98)
    unless valid do throw (IO.userError s!"EthLib mismatch at record {i}")
  IO.println "512 EthLib point decompression vectors passed"
