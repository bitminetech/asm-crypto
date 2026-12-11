import Reference.X25519Invert

open Crypto.X25519.Add (modulus)
open Crypto.X25519.Invert (reference representative)
open EthLib.Base.ByteOrder (toLE)

private def checkRow (row : String) : IO Unit := do
  let [left, right] := row.splitOn " "
    | throw (IO.userError s!"Malformed inversion vector: {row}")
  let some input := left.toNat?
    | throw (IO.userError s!"Malformed input: {left}")
  let some expected := right.toNat?
    | throw (IO.userError s!"Malformed residue: {right}")
  let bytes := toLE 32 input
  unless (reference bytes).val == expected && representative bytes % modulus == expected do
    throw (IO.userError s!"EthLib inversion mismatch for {input}")

def main (args : List String) : IO Unit := do
  let [path] := args
    | throw (IO.userError "Pass the native boundary grid file")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  unless !rows.isEmpty do
    throw (IO.userError "Empty inversion grid")
  for row in rows do checkRow row
  IO.println s!"PASS {rows.length} inversion inputs against the pinned EthLib field power"
