import Proofs.HKDFSHA256.Layout
import Proofs.HMACSHA256.RegionSlice
import Proofs.Borrow

namespace Crypto.HKDFSHA256

open Crypto.Baseline Crypto.Reference Crypto.HMACSHA256

/-- Independently established extents for all user buffers. The stack
reservation is supplied by the ISA-specific ABI profile. -/
structure ExpandBuffers where
  prk : Region
  info : Region
  length : Address
  scratch : Region
  output : Region
  stack : Region

def ExpandBuffers.lengthRegion (b : ExpandBuffers) : Region := ⟨b.length, 8⟩

def ExpandBuffers.scope (b : ExpandBuffers) (code : Address → Prop) : BorrowScope where
  shared p := code p ∨ b.prk.Contains p ∨ b.info.Contains p ∨ b.lengthRegion.Contains p
  exclusive p := b.scratch.Contains p ∨ b.output.Contains p ∨ b.stack.Contains p

def ExpandBuffers.inputDisjoint (b : ExpandBuffers) (r : Region) : Prop :=
  r.Disjoint b.prk ∧ r.Disjoint b.info ∧ r.Disjoint b.lengthRegion

structure ExpandBuffers.Valid (b : ExpandBuffers) (code : Address → Prop) : Prop where
  prk : b.prk.Valid
  info : b.info.Valid
  length : b.lengthRegion.Valid
  scratch : b.scratch.Valid
  output : b.output.Valid
  stack : b.stack.Valid
  scratchInput : b.inputDisjoint b.scratch
  outputInput : b.inputDisjoint b.output
  stackInput : b.inputDisjoint b.stack
  scratchOutput : b.scratch.Disjoint b.output
  stackScratch : b.stack.Disjoint b.scratch
  stackOutput : b.stack.Disjoint b.output
  codeReadOnly : ∀ p, code p → ¬ (b.scope code).exclusive p

/-- The SHA-256 limit includes the pad, previous digest and counter.
The capacity guards still handle all independently valid undersized extents. -/
structure ExpandData (b : ExpandBuffers) (mem : Arm64.Memory) (prk info : ByteList) (length : Nat) : Prop where
  prkLayout : prk.WellFormed
  infoLayout : info.WellFormed
  prkFits : prk.size ≤ b.prk.bytes
  infoFits : info.size ≤ b.info.bytes
  prkSize : prk.size < 2 ^ 64
  infoSize : info.size < 2 ^ 64
  prkLength : prk.bytes.size < 2 ^ 61
  infoLength : info.bytes.size < 2 ^ 61 - 97
  prkBytes : EncodedByteList mem b.prk.base prk
  infoBytes : EncodedByteList mem b.info.base info
  lengthSize : length < 2 ^ 64
  lengthBytes : mem.read64 b.length = BitVec.ofNat 64 length
  scratchMin : 8 ≤ b.scratch.bytes
  scratchSize : b.scratch.bytes < 2 ^ 64
  scratchBytes : mem.read64 b.scratch.base = BitVec.ofNat 64 b.scratch.bytes
  outputMin : 8 ≤ b.output.bytes
  outputSize : b.output.bytes < 2 ^ 64
  outputBytes : mem.read64 b.output.base = BitVec.ofNat 64 b.output.bytes

/-- The public information includes every offset and count read by the
assembly. The key, previous digest and initialized scratch are private. -/
structure ExpandPublic (a b : ExpandBuffers) (prkA infoA prkB infoB : ByteList)
    (n m : Nat) : Prop where
  prkAddress : a.prk.base = b.prk.base
  infoAddress : a.info.base = b.info.base
  lengthAddress : a.length = b.length
  scratchAddress : a.scratch.base = b.scratch.base
  outputAddress : a.output.base = b.output.base
  stackAddress : a.stack.base = b.stack.base
  length : n = m
  scratchCapacity : a.scratch.bytes = b.scratch.bytes
  outputCapacity : a.output.bytes = b.output.bytes
  prkOffset : prkA.offset = prkB.offset
  prkCount : prkA.bytes.size = prkB.bytes.size
  infoOffset : infoA.offset = infoB.offset
  infoCount : infoA.bytes.size = infoB.bytes.size

end Crypto.HKDFSHA256
