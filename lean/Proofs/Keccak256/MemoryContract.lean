import Proofs.Borrow
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.Keccak256

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

structure CallMemory where
  input : Region
  digest : Region
  frame : Region
  image : Region

def CallMemory.header (memory : CallMemory) : Region :=
  ⟨memory.input.base + 8#64, 16⟩

def CallMemory.payload (memory : CallMemory) (message : Crypto.Reference.ByteList) : Region :=
  ⟨memory.input.base + BitVec.ofNat 64 message.offset, message.bytes.size⟩

def CallMemory.scope (memory : CallMemory) : BorrowScope where
  shared p := memory.input.Contains p ∨ memory.image.Contains p
  exclusive p := memory.digest.Contains p ∨ memory.frame.Contains p

def CallMemory.reads (memory : CallMemory) (message : Crypto.Reference.ByteList) (p : Address) : Prop :=
  memory.header.Contains p ∨ (memory.payload message).Contains p ∨ memory.frame.Contains p ∨ memory.image.Contains p

structure CallMemory.Valid (memory : CallMemory) (message : Crypto.Reference.ByteList) (authority : Authority) : Prop where
  layout : message.WellFormed
  sizeFits : message.size < 2^64
  extent : message.size ≤ memory.input.bytes
  inputValid : memory.input.Valid
  digestValid : memory.digest.Valid
  frameValid : memory.frame.Valid
  imageValid : memory.image.Valid
  inputAligned : memory.input.base.toNat % 8 = 0
  digestAligned : memory.digest.base.toNat % 8 = 0
  digestInput : memory.digest.Disjoint memory.input
  digestFrame : memory.digest.Disjoint memory.frame
  digestImage : memory.digest.Disjoint memory.image
  frameInput : memory.frame.Disjoint memory.input
  frameImage : memory.frame.Disjoint memory.image
  inputRead : ∀ p, memory.input.Contains p → authority.readable p
  frameRead : ∀ p, memory.frame.Contains p → authority.readable p
  imageRead : ∀ p, memory.image.Contains p → authority.readable p
  frameWrite : ∀ p, memory.frame.Contains p → authority.writable p
  digestWrite : ∀ p, memory.digest.Contains p → authority.writable p

theorem CallMemory.Valid.usedExtent {memory : CallMemory} {message : Crypto.Reference.ByteList}
    {authority : Authority} (valid : memory.Valid message authority) :
    message.offset + message.bytes.size ≤ memory.input.bytes := by
  have ⟨_, _, position, used⟩ := valid.layout
  have capacity := valid.extent
  omega

theorem CallMemory.Valid.countFits {memory : CallMemory} {message : Crypto.Reference.ByteList}
    {authority : Authority} (valid : memory.Valid message authority) : message.bytes.size < 2^64 := by
  have size := valid.sizeFits
  have := valid.layout.2.2.2
  omega

theorem CallMemory.Valid.header_inside {memory : CallMemory} {message : Crypto.Reference.ByteList}
    {authority : Authority} (valid : memory.Valid message authority) {p : Address}
    (inside : memory.header.Contains p) : memory.input.Contains p := by
  have fits := valid.usedExtent
  have start := valid.layout.1
  have endAddress := valid.inputValid
  change memory.input.base.toNat + memory.input.bytes ≤ 2^64 at endAddress
  have address : (memory.input.base + 8#64).toNat = memory.input.base.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : Address).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  change (memory.input.base + 8#64).toNat ≤ p.toNat ∧
    p.toNat < (memory.input.base + 8#64).toNat + 16 at inside
  rw [address] at inside
  exact ⟨by omega, by omega⟩

theorem CallMemory.Valid.header_valid {memory : CallMemory} {message : Crypto.Reference.ByteList}
    {authority : Authority} (valid : memory.Valid message authority) : memory.header.Valid := by
  have fits := valid.usedExtent
  have start := valid.layout.1
  have endAddress := valid.inputValid
  change memory.input.base.toNat + memory.input.bytes ≤ 2^64 at endAddress
  change (memory.input.base + 8#64).toNat + 16 ≤ 2^64
  have address : (memory.input.base + 8#64).toNat = memory.input.base.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : Address).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem CallMemory.Valid.payload_address {memory : CallMemory} {message : Crypto.Reference.ByteList}
    {authority : Authority} (valid : memory.Valid message authority) (nonempty : 0 < message.bytes.size) :
    (memory.payload message).base.toNat = memory.input.base.toNat + message.offset := by
  have fits := valid.usedExtent
  have endAddress := valid.inputValid
  change memory.input.base.toNat + memory.input.bytes ≤ 2^64 at endAddress
  have off : message.offset < 2^64 := by omega
  change (memory.input.base + BitVec.ofNat 64 message.offset).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt off, Nat.mod_eq_of_lt (by omega)]

theorem CallMemory.Valid.payload_valid {memory : CallMemory} {message : Crypto.Reference.ByteList}
    {authority : Authority} (valid : memory.Valid message authority) : (memory.payload message).Valid := by
  by_cases empty : message.bytes.size = 0
  · change (memory.payload message).base.toNat + message.bytes.size ≤ 2^64
    have := (memory.payload message).base.isLt
    omega
  have fits := valid.usedExtent
  have endAddress := valid.inputValid
  change memory.input.base.toNat + memory.input.bytes ≤ 2^64 at endAddress
  change (memory.payload message).base.toNat + message.bytes.size ≤ 2^64
  rw [valid.payload_address (by omega)]
  omega

theorem CallMemory.Valid.payload_inside {memory : CallMemory} {message : Crypto.Reference.ByteList}
    {authority : Authority} (valid : memory.Valid message authority) {p : Address}
    (inside : (memory.payload message).Contains p) : memory.input.Contains p := by
  have fits := valid.usedExtent
  change (memory.payload message).base.toNat ≤ p.toNat ∧
    p.toNat < (memory.payload message).base.toNat + message.bytes.size at inside
  rw [valid.payload_address (by omega)] at inside
  exact ⟨by omega, by omega⟩

theorem CallMemory.Valid.read_protected {memory : CallMemory} {message : Crypto.Reference.ByteList}
    {authority : Authority} (valid : memory.Valid message authority) {p : Address}
    (read : memory.reads message p) : memory.scope.protected p := by
  rcases read with header | payload | frame | image
  · exact .inl (.inl (valid.header_inside header))
  · exact .inl (.inl (valid.payload_inside payload))
  · exact .inr (.inr frame)
  · exact .inl (.inr image)

theorem CallMemory.Valid.frame_outside {memory : CallMemory} {message : Crypto.Reference.ByteList}
    {authority : Authority} (valid : memory.Valid message authority) {p : Address}
    (outside : memory.input.Contains p ∨ memory.digest.Contains p ∨ memory.image.Contains p) :
    memory.frame.bytes ≤ (p - memory.frame.base).toNat := by
  apply caller_outside_delta memory.frame valid.frameValid
  intro inside
  rcases outside with input | digest | image
  · exact valid.frameInput p ⟨inside, input⟩
  · exact valid.digestFrame p ⟨digest, inside⟩
  · exact valid.frameImage p ⟨inside, image⟩

end Crypto.Keccak256
