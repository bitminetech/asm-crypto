import Reference.Secp256k1ECDH

open Crypto.Secp256k1.ECDH

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected packed vector file")
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == 512 * 99 do throw (IO.userError "wrong record count")
  for i in [:512] do
    let start := 99 * i
    let key := (bytes.extract start (start + 33)).data
    let key33 : Vector UInt8 33 ← if h : key.size = 33 then pure ⟨key, h⟩ else throw (IO.userError "short key")
    let secret := (bytes.extract (start + 33) (start + 65)).data
    let scalar : Vector UInt8 32 ← if h : secret.size = 32 then pure ⟨secret,h⟩ else throw (IO.userError "short scalar")
    let valid := match reference key33 scalar with
      | .invalidPeer => bytes[start + 65]! == 5
      | .invalidScalar => bytes[start + 65]! == 4
      | .shared out => bytes[start + 65]! == 0 && ByteArray.mk out.toArray == bytes.extract (start + 66) (start + 99)
    unless valid do throw (IO.userError s!"EthLib mismatch at record {i}")
  IO.println "512 EthLib ECDH vectors passed"
