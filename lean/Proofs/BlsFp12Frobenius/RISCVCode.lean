import Models.BlsFp12FrobeniusImage
import Proofs.AES128CTR.RISCV64Code
import Proofs.RISCV64.Borrowing

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (AccessEvent)
open Crypto.RISCV64 (CPU Reg Addr Access memoryEvent)

inductive Op where
  | ordinary (op : Crypto.AES128CTR.RISCV64.Op)
  | unsignedHalfword (dst base : Reg) (offset : BitVec 12)
  deriving DecidableEq

def decodeChunk (bytes : Array UInt8) : Option Op := do
  if let some op := Crypto.AES128CTR.RISCV64.decodeChunk bytes then return .ordinary op
  guard (bytes.size = 4)
  let word : BitVec 32 := BitVec.ofNat 32 ((bytes[0]!).toNat +
    (bytes[1]!).toNat * 2^8 + (bytes[2]!).toNat * 2^16 + (bytes[3]!).toNat * 2^24)
  guard ((word &&& 0x707f) = 0x5003)
  return .unsignedHalfword ((word >>> 7).setWidth 5) ((word >>> 15).setWidth 5) ((word >>> 20).setWidth 12)

def Op.step : Op → CPU → CPU
  | .ordinary op, s => op.step s
  | .unsignedHalfword dst base offset, s =>
    (s.advance 4).put dst ((s.mem.read16 (s.reg base + offset.signExtend 64)).zeroExtend 64)

inductive Observation where
  | native (access : Access)
  | halfwordRead (address : Addr)
  deriving DecidableEq

def Observation.event : Observation → AccessEvent
  | .native access => memoryEvent access
  | .halfwordRead address =>
    ⟨fun p => ∃ j < 2, p = address + BitVec.ofNat 64 j, fun _ => False, fun _ => False, fun _ => False⟩

def Op.accesses : Op → CPU → List Observation
  | .ordinary op, s => (op.accesses s).map .native
  | .unsignedHalfword _ base offset, s =>
    [.native (.fetch s.pc 4), .halfwordRead (s.reg base + offset.signExtend 64)]

theorem position_decodes : decodeChunk #[0x83, 0xda, 0x02, 0] = some (.unsignedHalfword 21 5 0) := by
  decide +kernel

theorem degree_decodes : decodeChunk #[0x03, 0xdb, 0x22, 0] = some (.unsignedHalfword 22 5 2) := by
  decide +kernel

theorem linked_decodes : (riscvInstructions.mapM decodeChunk).isSome = true := by decide +kernel

end Crypto.BlsFp12Frobenius.RISCV64
