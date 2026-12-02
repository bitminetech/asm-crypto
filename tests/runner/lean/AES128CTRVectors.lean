import Reference.AES128CTR

namespace AES128CTRVectors

open Crypto.Reference (aes128Ctr aes128CtrRequired ByteList)

structure Cursor where
  bytes : ByteArray
  position : Nat := 0

def Cursor.take (cursor : Cursor) (size : Nat) : IO (ByteArray × Cursor) := do
  let stop := cursor.position + size
  if stop > cursor.bytes.size then
    throw (IO.userError "truncated CTR vector file")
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
  let (magic, cursor) ← (Cursor.mk bytes 0).take 8
  unless magic == "CRYPTOV2".toUTF8 do throw (IO.userError "bad vector magic")
  let (count, start) ← cursor.number
  unless count > 0 do throw (IO.userError "empty CTR vector file")
  let mut cursor := start
  for index in [:count] do
    let (kind, next) ← cursor.number
    unless kind == 4 do throw (IO.userError "expected a CTR vector")
    let (_, next) ← next.blob
    let (key, next) ← next.take 16
    let (counter, next) ← next.take 16
    let (input, next) ← next.blob
    let (expected, next) ← next.blob
    cursor := next
    let keyBlock : Vector UInt8 16 := Vector.ofFn (fun i => key[i.val]!)
    let counterBlock : Vector UInt8 16 := Vector.ofFn (fun i => counter[i.val]!)
    let plain : ByteList := ⟨24 + input.size, 24, input⟩
    let capacity := aes128CtrRequired plain
    let (status, output) := aes128Ctr keyBlock counterBlock plain capacity
    match output with
    | some result =>
      unless status == 0 && result.size == capacity && result.offset == 24 && result.bytes == expected do
        throw (IO.userError s!"{path}: case {index} differs from the expected CTR output")
    | none => throw (IO.userError s!"{path}: case {index} rejected a sufficient output capacity")
    match aes128Ctr keyBlock counterBlock plain (capacity - 1) with
    | (1, none) => pure ()
    | _ => throw (IO.userError s!"{path}: case {index} accepted an insufficient output capacity")
  unless cursor.position == bytes.size do throw (IO.userError "trailing CTR vector bytes")
  IO.println s!"{path}: {count} CTR reference vectors passed"

end AES128CTRVectors

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "usage: AES128CTRVectors FILE.bin ...")
  for path in args do AES128CTRVectors.runFile path
