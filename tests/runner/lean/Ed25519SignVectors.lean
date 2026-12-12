import Reference.Ed25519SignRFC

namespace Ed25519SignVectors

open Crypto.Reference.Ed25519SignRFC (Scalar reference)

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

def runFile (path : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  let (magic, start) ← (Cursor.mk bytes 0).take 8
  unless magic == "CRYPTOV2".toUTF8 do throw (IO.userError "bad Ed25519 vector magic")
  let (count, start) ← start.number
  let mut cursor := start
  let mut signed := 0
  for index in [:count] do
    let (kind, next) ← cursor.number
    let (name, next) ← next.blob
    let (key, next) ← next.take 32
    match kind with
    | 18 =>
      let (_, next) ← next.take 32
      cursor := next
    | 19 =>
      let (message, next) ← next.blob
      let (expected, next) ← next.take 64
      let seed : Scalar := Vector.ofFn fun i => key[i.val]!
      let (status, result) := reference seed message
      unless status == 0 && result.toArray == expected.data do
        throw (IO.userError s!"{path}: signing vector {index} ({String.fromUTF8! name}) disagrees")
      signed := signed + 1
      cursor := next
    | 20 =>
      let (_, next) ← next.blob
      let (_, next) ← next.take 80
      cursor := next
    | _ => throw (IO.userError s!"{path}: unexpected vector kind {kind}")
  unless cursor.position == bytes.size do throw (IO.userError "trailing Ed25519 vector bytes")
  IO.println s!"{path}: {signed} Ed25519 signing vectors passed"

end Ed25519SignVectors

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "usage: Ed25519SignVectors FILE.bin ...")
  for path in args do Ed25519SignVectors.runFile path
