import Reference.SHA512Blocks

open Crypto.Reference.SHA512Blocks (readState sha512Blocks writeState)
open EthLib.Base.ByteOrder (ofLE)

private def bytes64 (bytes : ByteArray) (offset : Nat) : Vector UInt8 64 :=
  Vector.ofFn fun i => bytes[offset + i.val]!

private def number (bytes : ByteArray) (offset : Nat) : Nat :=
  ofLE (Vector.ofFn fun j : Fin 8 => bytes[offset + j.val]!)

def main (args : List String) : IO Unit := do
  let [path] := args
    | throw (IO.userError "usage: SHA512BlocksVectors FILE")
  let bytes ← IO.FS.readBinFile path
  unless bytes.size ≥ 8 do
    throw (IO.userError "missing vector count")
  let count := number bytes 0
  let mut offset := 8
  for i in [:count] do
    unless offset + 72 ≤ bytes.size do
      throw (IO.userError "missing block vector input")
    let blocks := number bytes offset
    let hash := readState (bytes64 bytes (offset + 8))
    let start := offset + 72
    let finish := start + 128 * blocks
    unless finish + 64 ≤ bytes.size do
      throw (IO.userError "missing block vector output")
    let result := sha512Blocks hash (bytes.extract start finish).data blocks
    unless result.1 == 0 && writeState result.2 == bytes64 bytes finish do
      throw (IO.userError s!"block vector {i} failed")
    offset := finish + 64
  unless offset == bytes.size do
    throw (IO.userError "trailing block vector bytes")
  IO.println s!"PASS SHA-512 block vectors: {count}"
