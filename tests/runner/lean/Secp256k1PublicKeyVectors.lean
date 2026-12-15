import Reference.Secp256k1PublicKeyEthLib

open Crypto.Secp256k1.PublicKey

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected packed vector file")
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == 256 * 66 do throw (IO.userError "wrong record count")
  for i in [:256] do
    let start := 66 * i
    let key := (bytes.extract start (start + 32)).data
    let key32 : Vector UInt8 32 ← if h : key.size = 32 then pure ⟨key, h⟩ else throw (IO.userError "short key")
    let result := ethlibReference key32
    let valid := match result with
      | none => bytes[start + 32]! == 4
      | some out => bytes[start + 32]! == 0 && out == bytes.extract (start + 33) (start + 66)
    unless valid do throw (IO.userError s!"EthLib mismatch at record {i}")
  IO.println "256 EthLib public key vectors passed"
