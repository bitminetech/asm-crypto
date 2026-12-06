import Proofs.AES128GCMAE.ARMImages

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.AES128CTR.ARM64 (CtrRoutine)

inductive CallSite
  | schedule | firstBlocks | ciphertext | associated | authenticatedCiphertext | lengths
  deriving DecidableEq

def CallSite.offset : CallSite → Nat
  | .schedule => 0x58
  | .firstBlocks => 0xa8
  | .ciphertext => 0xcc
  | .associated => 0xec
  | .authenticatedCiphertext => 0x100
  | .lengths => 0x134

def CallSite.target : CallSite → Nat
  | .schedule => expandOffset
  | .firstBlocks => encryptOffset
  | .ciphertext => ctrOffset
  | .associated | .authenticatedCiphertext | .lengths => ghashOffset

def CallSite.operation (site : CallSite) : Instr :=
  .bl (BitVec.ofNat 64 (site.target - site.offset))

set_option maxRecDepth 9000 in
theorem CallSite.decoded (site : CallSite) :
    decodeAt (routineImage instructions) site.offset = some site.operation := by
  cases site <;> decide +kernel

theorem CallSite.address (site : CallSite) (base : BitVec 64) :
    base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 (site.target - site.offset) =
      base + BitVec.ofNat 64 site.target := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fits : site.offset ≤ site.target := by cases site <;> decide +kernel
  rw [Nat.add_sub_of_le fits]

theorem addresses_match (base : BitVec 64) :
    base + BitVec.ofNat 64 CallSite.schedule.target = CtrRoutine.expand.address (aesBase base) ∧
    base + BitVec.ofNat 64 CallSite.firstBlocks.target = CtrRoutine.encrypt.address (aesBase base) ∧
    base + BitVec.ofNat 64 CallSite.ciphertext.target = CtrRoutine.xor.address (aesBase base) ∧
    base + BitVec.ofNat 64 CallSite.associated.target = hashBase base ∧
    base + BitVec.ofNat 64 CallSite.authenticatedCiphertext.target = hashBase base ∧
    base + BitVec.ofNat 64 CallSite.lengths.target = hashBase base := by
  obtain ⟨expand, encrypt, ctr⟩ := linked_addresses base
  exact ⟨expand.symm, encrypt.symm, ctr.symm, rfl, rfl, rfl⟩

end Crypto.AES128GCMAE.ARM64
