import Proofs.Ed25519Verify.ARM64MultiplyProgress
import Proofs.Ed25519Verify.ARM64PointBytes

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PointMul.ARM64 (inputScalar inputPoint scalarAt)
open Crypto.Ed25519.PointEncode (WellFormed PointBytes)
open Crypto.Ed25519.PointMul (Result ScalarBytes)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PublicKey (basePointBytes basePointBytes_formed)
open private multiplyArgs from Proofs.Ed25519Verify.ARM64MultiplyProgress

structure BasePointInput (base : BitVec 64) (scope : BorrowScope) (root : State) : Prop where
  read : RootRead scope root ⟨base + 0x1670#64, 128⟩
  bytes : pointAt root (base + 0x1670#64) = basePointBytes

theorem BasePointInput.load {base scope root before entry text}
    (q : PreludeInput base scope root text) (c : RootCursor base scope root before 176)
    (ad : RootCursor base scope root entry 1968) (args : ChildArgs .baseMul base before entry)
    (b : BasePointInput base scope root) (s : RootScalars base scope root) :
    LoadedMultiply .basePoint ad before (signatureS root) basePointBytes basePointBytes_formed := by
  obtain ⟨ps, pp, _⟩ := multiplyArgs (call := .basePoint) args
  change entry.readReg64 .x0 = before.readReg64 .x21 + 32#64 at ps
  rw [c.registers.2.2.1] at ps
  change entry.readReg64 .x1 = base + 0x1670#64 at pp
  have sEq : inputScalar entry = ⟨root.readReg64 .x2 + 32#64, 32⟩ :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) ps
  have pEq : inputPoint entry = ⟨base + 0x1670#64, 128⟩ :=
    congrArg (fun p => (⟨p, 128⟩ : Region)) pp
  refine ⟨sEq.symm ▸ s.s.multiplyOperand q ad (by decide),
    pEq.symm ▸ b.read.multiplyOperand q ad (by decide), ?_, ?_⟩
  · rw [sEq, scalarAt_field]
    exact s.s.field ad
  · rw [pEq]
    exact (pointAt_sameCells b.read.valid (fun p h =>
      ad.externalCells p (b.read.owns p h) (fun inside => b.read.outside p ⟨inside, h⟩))).trans b.bytes

theorem loadKey {base scope root before entry text key scalar}
    (q : PreludeInput base scope root text) (c : RootCursor base scope root before 192)
    (ad : RootCursor base scope root entry 1968) (args : ChildArgs .keyMul base before entry)
    (same : SameCellsOn scope.protected before.mem entry.mem)
    (scalarValue : fieldAt before (before.sp + 448#64) = scalar)
    (pointValue : pointAt before before.sp = key) (good : WellFormed key) :
    LoadedMultiply .publicKey ad before scalar key good := by
  obtain ⟨a, b, _⟩ := multiplyArgs (call := .publicKey) args
  have ps : entry.readReg64 .x0 = entry.sp + 448#64 := a.trans (congrArg (· + 448#64) args.sp.symm)
  have pp : entry.readReg64 .x1 = entry.sp := b.trans args.sp.symm
  have sEq : inputScalar entry = slot entry 448 32 := by rw [inputScalar, ps, slot]
  have pEq : inputPoint entry = slot entry 0 128 := by simp [inputPoint, pp, slot]
  refine ⟨sEq.symm ▸ ad.stackMultiplyOperand q 448 32 256 (by decide) (by decide) (.inr (by decide)),
    pEq.symm ▸ ad.stackMultiplyOperand q 0 128 256 (by decide) (by decide) (.inl (by decide)), ?_, ?_⟩
  · rw [scalarAt_field]
    change fieldAt entry (entry.readReg64 .x0) = scalar
    rw [ps]
    exact (c.fieldStable ad q.privateStack (offset := 448) (by decide) (fun p own => (same p own).symm)).trans scalarValue
  · change pointAt entry (entry.readReg64 .x1) = key
    rw [pp, ad.sameStack c]
    have fit : (slot before 0 128).Valid := rootSlice c.sp 0 128 ▸ (c.stack.slice 1216 128 (by decide)).1
    refine (pointAt_sameCells (by simpa [slot] using fit) ?_).trans pointValue
    intro p hit
    exact (same p (c.slotProtected (n := 0) (k := 128) (by decide) q.privateStack p (by simpa [slot] using hit))).symm

end Crypto.Ed25519.Verify.ARM64
