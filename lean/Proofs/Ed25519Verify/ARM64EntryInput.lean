import Proofs.Ed25519Verify.ARM64NegatedProducts
import Proofs.Ed25519Verify.ARM64GroupTail

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference (ByteList)
open Crypto.Ed25519.Hash.ARM64 (LinkProfile)
open Crypto.Ed25519.Sign.ARM64 (HashMessage)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside stackRegion_valid)
open Crypto.Ed25519.PointDecode.ARM64 (rawEncoding)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Reference.Ed25519VerifyRFC (reference Result)

structure EntryInput (profile : LinkProfile) (base : BitVec 64) (scope : BorrowScope) (root : State) (text : Region) where
  prelude : PreludeInput base scope root text
  products : ProductResources profile base scope root text
  negation : NegateImage base text root
  addition : AddImages base text root.mem
  encoding : EncodeImages base text root.mem
  flag : RootWrite scope root (flagArea root)
  flagText : (flagArea root).Disjoint text
  message : ByteList
  extent : Nat
  messageRead : RootRead scope root ⟨root.readReg64 .x1, extent⟩
  messageAligned : (root.readReg64 .x1).toNat % 8 = 0
  messageLayout : message.WellFormed
  messageFits : message.size ≤ extent
  messageEncoded : EncodedByteList root.mem (root.readReg64 .x1) message

def EntryInput.spec {profile base scope root text} (c : EntryInput profile base scope root text) : Result :=
  reference (rawEncoding root) c.message.bytes (signatureR root) (signatureS root)

structure SamePublic {profile base scopeL scopeR s t text}
    (a : EntryInput profile base scopeL s text) (b : EntryInput profile base scopeR t text) : Prop where
  caller : EntryPublic s t
  offset : a.message.offset = b.message.offset
  size : a.message.bytes.size = b.message.bytes.size

private theorem regionEnds {a b : Region} (va : a.Valid) (vb : b.Valid)
    (pa : 0 < a.bytes) (pb : 0 < b.bytes) (apart : a.Disjoint b) :
    a.base.toNat + a.bytes ≤ b.base.toNat ∨ b.base.toNat + b.bytes ≤ a.base.toNat := by
  change a.base.toNat + a.bytes ≤ 2^64 at va
  change b.base.toNat + b.bytes ≤ 2^64 at vb
  by_contra! clash
  let start := max a.base.toNat b.base.toNat
  have fit : start < 2^64 := by dsimp [start]; omega
  refine apart (BitVec.ofNat 64 start) ⟨?_, ?_⟩
  · change (a.base.toNat ≤ (BitVec.ofNat 64 start).toNat ∧ (BitVec.ofNat 64 start).toNat < a.base.toNat + a.bytes)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    dsimp [start]
    omega
  · change (b.base.toNat ≤ (BitVec.ofNat 64 start).toNat ∧ (BitVec.ofNat 64 start).toNat < b.base.toNat + b.bytes)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    dsimp [start]
    omega

theorem EntryInput.hashMessage {profile base scope root text} (c : EntryInput profile base scope root text) :
    HashMessage root.mem (root.readReg64 .x1) (root.sp - 128#64) c.message c.extent := by
  have space := c.prelude.stack.space
  have valid := stackRegion_valid root.sp 1920 space
  let area : Region := ⟨root.readReg64 .x1, c.extent⟩
  have areaValid : area.Valid := c.messageRead.valid
  have size : 24 ≤ c.message.size := c.messageLayout.1.trans c.messageLayout.2.2.1
  have layout := c.messageLayout.2.2.2
  have extent := c.messageFits
  have disjoint := regionEnds valid areaValid (by change 0 < 1920; decide) (by change 0 < c.extent; omega) c.messageRead.outside
  have bounded : 1920 + c.extent ≤ 2^64 := by
    change (localFrame root.sp).base.toNat + 1920 ≤ area.base.toNat ∨
      area.base.toNat + c.extent ≤ (localFrame root.sp).base.toNat at disjoint
    change area.base.toNat + c.extent ≤ 2^64 at areaValid
    change (localFrame root.sp).base.toNat + 1920 ≤ 2^64 at valid
    omega
  have frame : Crypto.Ed25519.Sign.ARM64.localFrame (root.sp - 128#64) =
      regionSlice (localFrame root.sp) 0 1792 := by
    change (⟨root.sp - 128#64 - 1792#64, 1792⟩ : Region) = ⟨root.sp - 1920#64 + 0#64, 1792⟩
    rw [BitVec.sub_sub, BitVec.add_zero]
    rfl
  refine ⟨c.messageRead.valid, by omega, c.messageAligned, c.messageLayout, c.messageFits, c.messageEncoded,
    c.messageRead.readable, ?_, by omega⟩
  rw [frame]
  intro p h
  exact c.messageRead.outside p ⟨regionSlice_inside _ _ _ valid (by change 1792 ≤ 1920; decide) p h.1, h.2⟩

end Crypto.Ed25519.Verify.ARM64
