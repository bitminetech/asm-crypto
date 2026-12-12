import Reference.KzgDomain

def main (args : List String) : IO UInt32 := do
  let [output] := args | throw (IO.userError "expected one output file path")
  IO.FS.writeBinFile output
    ⟨Crypto.Kzg.Domain.reference.foldl (fun bytes row => bytes ++ row.toArray) #[]⟩
  return 0
