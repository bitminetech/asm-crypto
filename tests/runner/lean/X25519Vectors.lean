import Proofs.X25519.Specification

namespace X25519Vectors

open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Ladder (referenceResult)

structure Cursor where
  bytes : ByteArray
  position : Nat := 0

def Cursor.take (cursor : Cursor) (size : Nat) : IO (ByteArray × Cursor) := do
  let stop := cursor.position + size
  if stop > cursor.bytes.size then
    throw (IO.userError "truncated X25519 vector file")
  return (cursor.bytes.extract cursor.position stop, { cursor with position := stop })

def Cursor.number (cursor : Cursor) : IO (Nat × Cursor) := do
  let (bytes, next) ← cursor.take 8
  let value := (List.range 8).foldl (fun value i => value + bytes[i]!.toNat * 2 ^ (8 * i)) 0
  return (value, next)

def Cursor.blob (cursor : Cursor) : IO (ByteArray × Cursor) := do
  let (length, next) ← cursor.number
  next.take length

def field (bytes : ByteArray) : FieldElement := Vector.ofFn (fun i => bytes[i.val]!)

def runFile (path : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  let (magic, cursor) ← (Cursor.mk bytes 0).take 8
  unless magic == "CRYPTOV2".toUTF8 do throw (IO.userError "bad X25519 vector magic")
  let (count, start) ← cursor.number
  unless count > 0 do throw (IO.userError "empty X25519 vector file")
  let mut cursor := start
  let mut success := 0
  let mut zeroCases := 0
  let before : FieldElement := Vector.ofFn (fun i => UInt8.ofNat (128 + i.val))
  for index in [:count] do
    let (kind, next) ← cursor.number
    unless kind == 12 do throw (IO.userError "expected an X25519 vector")
    let (name, next) ← next.blob
    let (scalar, next) ← next.take 32
    let (u, next) ← next.take 32
    let (status, next) ← next.number
    let (expected, next) ← next.take 32
    cursor := next
    let actual := referenceResult (field scalar) (field u) before
    let wanted := if status == 7 then before else field expected
    unless (status == 0 || status == 7) && actual.1.code == status && actual.2 == wanted do
      throw (IO.userError s!"{path}: case {index} ({String.fromUTF8! name}) differs from the X25519 status/output")
    if status == 0 then success := success + 1 else zeroCases := zeroCases + 1
  unless cursor.position == bytes.size do throw (IO.userError "trailing X25519 vector bytes")
  IO.println s!"{path}: {count} X25519 reference vectors passed ({success} success, {zeroCases} zero with unchanged output)"

end X25519Vectors

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "usage: X25519Vectors FILE.bin ...")
  for path in args do X25519Vectors.runFile path
