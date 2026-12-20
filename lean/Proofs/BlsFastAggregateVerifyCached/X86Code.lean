import Models.BlsFastAggregateVerifyCachedImage
import Proofs.BlsG1Uncompress.X86Code
import Proofs.BlsXmd.X86Code

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 9600000
namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open Crypto.BlsFastAggregateVerifyCached.Image

open X86

open Crypto.X86_64 (ByteReader byte fields immediate)

private def decodeExtra (bytes : Array UInt8) : ByteReader Op := do
  match ← byte bytes with
  | 0xf3 =>
    guard ((← byte bytes) == 0x48 && (← byte bytes) == 0xa5)
    return .repstrop .rep .movs .q
  | 0x0f =>
    guard ((← byte bytes) == 0x18)
    let f ← fields bytes 0
    guard (f.ext == 1)
    let .mem ea := f.rm | failure
    return .prefetch .t0 ea
  | rex =>
    guard (rex >= 0x48 && rex <= 0x4f && (← byte bytes) == 0x69)
    let f ← fields bytes (rex - 0x40)
    return .imulr .q f.r f.rm (some (← immediate bytes 4))

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some (op, length) := (decodeExtra bytes).run 0 then
    guard (length = bytes.size)
    return ⟨op,length⟩
  if let some i := BlsG1Uncompress.X86_64.decodeChunk bytes then return i
  let i ← BlsXmd.X86_64.decodeAt ⟨0,bytes⟩ 0
  guard (i.len = bytes.size)
  return i

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

def code (adx : Bool) : List Instr := (instructions adx).filterMap decodeChunk

theorem exact_code (adx : Bool) : (instructions adx).mapM decodeChunk = some (code adx) := by
  cases adx <;> decide +kernel

#print axioms exact_code
end Crypto.BlsFastAggregateVerifyCached.X86_64
