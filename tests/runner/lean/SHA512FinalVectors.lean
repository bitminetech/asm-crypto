import Reference.SHA512Final

namespace SHA512DigestVectors

structure Cursor where
  bytes : ByteArray
  position : Nat := 0

def Cursor.take (cursor : Cursor) (size : Nat) : IO (ByteArray × Cursor) := do
  let stop := cursor.position + size
  if stop > cursor.bytes.size then
    throw (IO.userError "truncated SHA-512 vector file")
  return (cursor.bytes.extract cursor.position stop, { cursor with position := stop })

def Cursor.number (cursor : Cursor) : IO (Nat × Cursor) := do
  let (bytes, next) ← cursor.take 8
  let value := (List.range 8).foldl (fun value i => value + bytes[i]!.toNat * 2 ^ (8 * i)) 0
  return (value, next)

def Cursor.blob (cursor : Cursor) : IO (ByteArray × Cursor) := do
  let (length, next) ← cursor.number
  next.take length

private def finalDigest (data : Array UInt8) : Vector UInt8 64 :=
  let count := BitVec.ofNat 64 data.size
  let tail := Vector.ofFn (fun i : Fin (count.toNat % 128) => data[data.size / 128 * 128 + i.val]!)
  let initial := Crypto.Reference.SHA512Blocks.compressBlocks Crypto.Reference.SHA512Block.initial
    (Crypto.Reference.SHA512Digest.messageBlocks data)
  (Crypto.Reference.SHA512Final.finalize ⟨initial, count, tail⟩).2.2

def runFile (path : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  let (magic, cursor) ← (Cursor.mk bytes 0).take 8
  unless magic == "CRYPTOV2".toUTF8 do
    throw (IO.userError "bad SHA-512 vector magic")
  let (count, start) ← cursor.number
  let mut cursor := start
  for index in [:count] do
    let (kind, next) ← cursor.number
    unless kind == 17 do
      throw (IO.userError s!"{path}: unexpected vector kind {kind}")
    let (name, next) ← next.blob
    let (data, next) ← next.blob
    let (want, next) ← next.take 64
    unless (finalDigest data.data).toArray == want.data do
      throw (IO.userError s!"{path}: vector {index} ({String.fromUTF8! name}) disagrees")
    cursor := next
  unless cursor.position == bytes.size do
    throw (IO.userError "trailing SHA-512 vector bytes")
  IO.println s!"{path}: {count} SHA-512 vectors passed"

end SHA512DigestVectors

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw (IO.userError "usage: SHA512DigestVectors FILE.bin ...")
  for path in args do
    SHA512DigestVectors.runFile path
