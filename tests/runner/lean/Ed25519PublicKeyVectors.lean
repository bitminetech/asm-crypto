import Reference.Ed25519PublicKey

namespace Ed25519PublicKeyVectors

open Crypto.X25519.Add (FieldElement)
open Crypto.Ed25519.PublicKey (reference)

structure Cursor where
  bytes : ByteArray
  position : Nat := 0

def Cursor.take (cursor : Cursor) (size : Nat) : IO (ByteArray × Cursor) := do
  let stop := cursor.position + size
  if stop > cursor.bytes.size then
    throw (IO.userError "truncated Ed25519 vector file")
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
  unless magic == "CRYPTOV2".toUTF8 do throw (IO.userError "bad Ed25519 vector magic")
  let (count, start) ← cursor.number
  let mut cursor := start
  let mut keys := 0
  for index in [:count] do
    let (kind, next) ← cursor.number
    let (name, next) ← next.blob
    let (key, next) ← next.take 32
    if kind == 18 then
      let (expected, next) ← next.take 32
      unless reference (field key) == field expected do
        throw (IO.userError s!"{path}: case {index} ({String.fromUTF8! name}) has a different public key")
      cursor := next
      keys := keys + 1
    else if kind == 19 || kind == 20 then
      let (_, next) ← next.blob
      let (_, next) ← next.take (if kind == 19 then 64 else 80)
      cursor := next
    else
      throw (IO.userError s!"{path}: unexpected vector kind {kind}")
  unless cursor.position == bytes.size do throw (IO.userError "trailing Ed25519 vector bytes")
  IO.println s!"{path}: {keys} Ed25519 public-key vectors passed"

end Ed25519PublicKeyVectors

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "usage: Ed25519PublicKeyVectors FILE.bin ...")
  for path in args do Ed25519PublicKeyVectors.runFile path
