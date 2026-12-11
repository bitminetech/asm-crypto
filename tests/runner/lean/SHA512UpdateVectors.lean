import Reference.SHA512Update

namespace SHA512UpdateVectors

open Crypto.Reference.SHA512Final (Input)
open Crypto.Reference.SHA512Blocks (readState writeState)
open Crypto.Reference.SHA512Update (update)
open EthLib.Base.ByteOrder (ofLE)

structure Cursor where
  bytes : ByteArray
  position : Nat := 0

def Cursor.take (cursor : Cursor) (size : Nat) : IO (ByteArray × Cursor) := do
  let stop := cursor.position + size
  if stop > cursor.bytes.size then
    throw (IO.userError "truncated SHA-512 update vector file")
  return (cursor.bytes.extract cursor.position stop, {cursor with position := stop})

def number (p : ByteArray) (offset : Nat) : Nat :=
  ofLE (Vector.ofFn fun i : Fin 8 => p[offset + i.val]!)

def state (p : ByteArray) : Input :=
  let count := BitVec.ofNat 64 (number p 64)
  ⟨readState (Vector.ofFn fun i : Fin 64 => p[i.val]!), count,
   Vector.ofFn fun i : Fin (count.toNat % 128) => p[72 + i.val]!⟩

def runFile (path : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  let (header, first) ← (Cursor.mk bytes 0).take 8
  let cases := number header 0
  let mut cursor := first
  for index in [:cases] do
    let (before, next) ← cursor.take 200
    let (after, next) ← next.take 200
    let (extent, next) ← next.take 8
    let (descriptor, next) ← next.take (number extent 0)
    let offset := number descriptor 8
    let size := number descriptor 16
    unless 24 ≤ offset ∧ offset % 8 = 0 ∧ offset + size ≤ descriptor.size do
      throw (IO.userError s!"vector {index}: invalid ByteList")
    let input := state before
    let want := state after
    let data := (descriptor.extract offset (offset + size)).data
    if fits : input.count.toNat + data.size < 2^64 then
      let (status, out) := update input data fits
      unless status == 0 && out.count == want.count &&
          (writeState out.chain).toArray == (writeState want.chain).toArray &&
          out.tail.toArray == want.tail.toArray do
        throw (IO.userError s!"vector {index}: SHA-512 update result disagrees")
    else
      throw (IO.userError s!"vector {index}: count overflow")
    cursor := next
  unless cursor.position == bytes.size do
    throw (IO.userError "trailing SHA-512 update vector bytes")
  IO.println s!"PASS {cases} SHA-512 streaming reference cases"

end SHA512UpdateVectors

def main (args : List String) : IO Unit := do
  match args with
  | [path] => SHA512UpdateVectors.runFile path
  | _ => throw (IO.userError "usage: SHA512UpdateVectors FILE.bin")
