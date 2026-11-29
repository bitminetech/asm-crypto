import Reference.HMACSHA256
import EthLib.Cryptography.Proofs.Hash.Hkdf

/-! The portable HKDF interface and the linked HMAC reference agree on
the byte encoding of Extract and each block of Expand. -/
namespace Crypto.Reference

open EthLib.Cryptography.Hash

def hkdfExtract (salt ikm : ByteList) (scratchCapacity : Nat) : HmacResult :=
  hmacSha256 salt ikm scratchCapacity

def hkdfMaxLength : Nat := 255 * 32

def hkdfExpandScratchRequired (info : ByteList) : Nat := 129 + info.bytes.size

def hkdfExpandOutputRequired (length : Nat) : Nat := 24 + length

def hkdfBlockCount (length : Nat) : Nat := (length + 31) / 32

/-- Use EthLib's RFC 5869 blocks for every key accepted by the assembly.
The assembly also accepts PRKs shorter than the digest length. -/
def hkdfExpandBytes (prk info : ByteArray) (length : Nat) : ByteArray :=
  (Hkdf.blocks prk info (hkdfBlockCount length)).extract 0 length

inductive HkdfExpandResult where
  | lengthTooLarge
  | bufferTooSmall
  | ok (output : ByteList)

def HkdfExpandResult.status : HkdfExpandResult → Nat
  | .lengthTooLarge => 2
  | .bufferTooSmall => 1
  | .ok _ => 0

/-- Capacity values include the size headers at the start of each buffer. -/
def hkdfExpand (prk info : ByteList) (length scratchCapacity outputCapacity : Nat) : HkdfExpandResult :=
  if hkdfMaxLength < length then .lengthTooLarge
  else if scratchCapacity < hkdfExpandScratchRequired info ∨ outputCapacity < hkdfExpandOutputRequired length then
    .bufferTooSmall
  else .ok ⟨outputCapacity, 24, hkdfExpandBytes prk.bytes info.bytes length⟩

/-- At iteration zero the saved previous block is empty. Later it is the
preceding 32-byte result, and the one-byte counter is always one-based. -/
def hkdfBlockMessage (prk info : ByteArray) (iteration : Nat) : ByteArray :=
  Hkdf.block prk info iteration ++ info ++ ⟨#[UInt8.ofNat (iteration + 1)]⟩

/-- The offset lets the info and the counter stay at their original addresses
when the previous block starts contributing 32 bytes. -/
def hkdfBlockInner (prk info : ByteList) (iteration scratchCapacity : Nat) : ByteList :=
  ⟨scratchCapacity - 8, if iteration = 0 then 56 else 24,
    Hmac.xorPad (Hmac.blockKey prk.bytes) Hmac.IPAD ++ hkdfBlockMessage prk.bytes info.bytes iteration⟩

end Crypto.Reference
