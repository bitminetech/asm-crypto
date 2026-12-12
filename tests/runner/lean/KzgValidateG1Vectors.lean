import Reference.KzgValidateG1
import EthLib.Base.Hex

open Crypto.KzgValidateG1 (reference)
open EthLib.Base (hexBytes? hexString)

private def checkVector (line : String) : Except String Unit := do
  let [encoded, expected] := line.splitOn " " | .error s!"invalid vector row: {line}"
  let some data := hexBytes? encoded.toList | .error s!"invalid hex: {encoded}"
  let input ← if h : data.size = 48 then
    pure (⟨data.data, h⟩ : Vector UInt8 48)
  else .error "invalid vector length"
  let actual := match reference input with
    | none => "error"
    | some point => (hexString (point.x.toList ++ point.y.toList ++ point.z.toList)).drop 2 |>.toString
  if actual = expected then pure ()
  else .error s!"vector disagreement for {encoded}: expected {expected}, got {actual}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected vector path")
  let lines ← IO.FS.lines path
  for line in lines do
    match checkVector line with
    | .ok () => pure ()
    | .error msg => throw (IO.userError msg)
  IO.println s!"PASS {lines.size} independent KZG G1 validator reference vectors"
