import Proofs.P256ModPow.Executable
import Reference.ModularAdd
import Reference.ModularSub

open Crypto.P256.ModPow

example (m a e : Vector UInt8 32) :
    executableBytes m a e = referenceBytes m a e := executableBytes_eq m a e

private def field (bytes : ByteArray) (start : Nat) : IO (Vector UInt8 32) := do
  let a := (bytes.extract start (start + 32)).data
  if h : a.size = 32 then return ⟨a,h⟩
  throw (IO.userError "short field")

def main (args : List String) : IO Unit := do
  let [op, path] := args | throw (IO.userError "expected operation and packed Montgomery records")
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == 200 * 128 do throw (IO.userError s!"wrong byte count {bytes.size}")
  for i in [:200] do
    let start := 128 * i
    let modulus ← field bytes start
    let base ← field bytes (start + 32)
    let exponent ← field bytes (start + 64)
    let result ← field bytes (start + 96)
    let expected ← match op with
      | "add" => pure (Crypto.P256.ModAdd.referenceBytes base exponent modulus)
      | "sub" => pure (Crypto.P256.ModSub.referenceDifference base exponent modulus)
      | "mul" => pure (Crypto.P256.ModMul.referenceBytes modulus base exponent)
      | "pow" => pure (executableBytes modulus base exponent)
      | _ => throw (IO.userError "unknown operation")
    unless expected == result do
      throw (IO.userError s!"P-256 {op} mismatch at record {i}")
  IO.println s!"200 P-256 modular {op} records passed"
