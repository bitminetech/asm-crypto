import Reference.Ed25519VerifyRFC

namespace Ed25519VerifyVectors

open Crypto.Reference.Ed25519VerifyRFC (reference)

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
  let mut checked := 0
  for index in [:count] do
    let (kind, next) ← cursor.number
    let (name, next) ← next.blob
    let (key, next) ← next.take 32
    match kind with
    | 18 =>
      let (_, next) ← next.take 32
      cursor := next
    | 19 =>
      let (_, next) ← next.blob
      let (_, next) ← next.take 64
      cursor := next
    | 20 =>
      let (message, next) ← next.blob
      let (r, next) ← next.take 32
      let (s, next) ← next.take 32
      let (status, next) ← next.number
      let (valid, next) ← next.number
      let fixed (b : ByteArray) : Vector UInt8 32 := Vector.ofFn fun i => b[i.val]!
      let result := reference (fixed key) message (fixed r) (fixed s)
      let expected := if status == 0 then some (valid == 1) else none
      unless result.status.toNat == status && result.valid == expected do
        throw (IO.userError s!"{path}: verification vector {index} ({String.fromUTF8! name}) disagrees")
      checked := checked + 1
      cursor := next
    | _ => throw (IO.userError s!"{path}: unexpected vector kind {kind}")
  unless cursor.position == bytes.size do throw (IO.userError "trailing Ed25519 vector bytes")
  IO.println s!"{path}: {checked} Ed25519 verification vectors passed"

end Ed25519VerifyVectors

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "usage: Ed25519VerifyVectors FILE.bin ...")
  for path in args do Ed25519VerifyVectors.runFile path
