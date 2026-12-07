import Proofs.Borrow
import Reference.SHA512Blocks

namespace Crypto.SHA512Blocks

open Crypto.Baseline (Address BorrowScope Region)
open Crypto.Reference.SHA512Block (Word)
open EthLib.Base.ByteOrder (toLE)

/-- Full input bytes and the initial 64-byte state. Typed length constrains
the data extent without restricting contents, including for a zero count. -/
structure Arguments where
  count : Word
  data : Vector UInt8 (128 * count.toNat)
  state : Vector UInt8 64

structure Addresses where
  hash : Address
  data : Address
  count : Address

def Addresses.hashRegion (args : Addresses) : Region := ⟨args.hash, 64⟩
def Addresses.dataRegion (args : Addresses) (count : Word) : Region :=
  ⟨args.data, 128 * count.toNat⟩
def Addresses.countRegion (args : Addresses) : Region := ⟨args.count, 8⟩

def Addresses.Aligned (args : Addresses) : Prop :=
  args.hash.toNat % 8 = 0 ∧ args.data.toNat % 8 = 0 ∧ args.count.toNat % 8 = 0

def Encoded (memory : Crypto.Baseline.Memory) (addresses : Addresses) (args : Arguments) : Prop :=
  (∀ i : Fin 64, memory (addresses.hash + BitVec.ofNat 64 i.val) = args.state[i].toBitVec) ∧
  (∀ i : Fin (128 * args.count.toNat), memory (addresses.data + BitVec.ofNat 64 i.val) = args.data[i].toBitVec) ∧
  (∀ i : Fin 8, memory (addresses.count + BitVec.ofNat 64 i.val) = (toLE 8 args.count.toNat)[i].toBitVec)

/-- The open calling convention supplies the private frame and an optional
immutable link slot. The core instruction image and K words are shared. -/
def scope (addresses : Addresses) (count : Word) (frame code constants link : Region) : BorrowScope where
  shared p := (addresses.dataRegion count).Contains p ∨ addresses.countRegion.Contains p ∨
    code.Contains p ∨ constants.Contains p ∨ link.Contains p
  exclusive p := addresses.hashRegion.Contains p ∨ frame.Contains p

structure EntryMemory (addresses : Addresses) (count : Word) (frame code constants link : Region) : Prop where
  alignment : addresses.Aligned
  hashValid : addresses.hashRegion.Valid
  countValid : addresses.countRegion.Valid
  dataValid : (addresses.dataRegion count).Valid
  frameValid : frame.Valid
  codeValid : code.Valid
  constantsValid : constants.Valid
  linkValid : link.Valid
  hashStack : addresses.hashRegion.Disjoint frame
  immutable : ∀ p, (scope addresses count frame code constants link).shared p →
    ¬ (scope addresses count frame code constants link).exclusive p

end Crypto.SHA512Blocks
