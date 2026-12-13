import Proofs.Ed25519Verify.ARM64ReduceProgress
import Proofs.Ed25519Verify.ARM64MultiplyInputs
import Proofs.Ed25519Verify.ChildComposition

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PointDecode.ARM64 (rawEncoding)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed coordinate)
open Crypto.Ed25519.PointMul (Affine normalize Result)
open Crypto.Ed25519.Hash.ARM64 (LinkProfile)
open Crypto.Ed25519.Sign.ARM64 (HashMessage)
open Crypto.Reference (ByteList)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PublicKey (basePointBytes basePointBytes_formed)
open EthLib.Base.ByteOrder (ofLE)

structure ProductResources (profile : LinkProfile) (base : BitVec 64) (scope : BorrowScope)
    (root : State) (text : Region) : Prop where
  scalars : RootScalars base scope root
  hash : HashImages profile base text root
  reduce : ReduceImages base scope text root.mem
  multiply : MultiplyText base text root
  basePoint : BasePointInput base scope root

def productsBound (base sp : BitVec 64) (n : Nat) :=
  (preludeTrace base sp).length + Crypto.Ed25519.PointDecode.ARM64.instructionBound + 11 + 8 + 5 +
    (18000 * n + 1221171) + 3 + 753 + 4 + 847701 + 4 + 847701

structure Products (root : State) (msg : ByteList) (out : State) where
  affine : Affine
  point : PointBytes
  valid : WellFormed point
  key : Crypto.Reference.Ed25519VerifyRFC.decode (rawEncoding root) = some affine
  normalized : normalize point valid = affine
  byBase : Result (signatureS root) basePointBytes (pointAt out (out.sp + 128#64)) basePointBytes_formed
  byKey : Result (ScalarReduce.reference (HashDigest root msg)) point (pointAt out (out.sp + 256#64)) valid

attribute [local irreducible] fieldAt ofLE in
set_option maxRecDepth 17000 in
set_option maxHeartbeats 2500000 in
private theorem decodedPoint {root atKey : State} {x y z w}
    (decoded : decodeCalls (rawEncoding root) = some (x,y,z,w))
    (data : fieldAt atKey atKey.sp = x ∧ fieldAt atKey (atKey.sp + 32#64) = y ∧
      fieldAt atKey (atKey.sp + 64#64) = z ∧ fieldAt atKey (atKey.sp + 96#64) = w) :
    ∃ (key : Affine) (valid : WellFormed (pointAt atKey atKey.sp)),
      Crypto.Reference.Ed25519VerifyRFC.decode (rawEncoding root) = some key ∧
      normalize (pointAt atKey atKey.sp) valid = key := by
  have h := PointDecode.decodeCalls_value (rawEncoding root)
  rw [decoded, Option.map_some] at h
  have coords := PointDecode.decodeCalls_coordinates decoded
  apply Crypto.Ed25519.Verify.decode_result h.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pointAt_coordinate]
    rw [show BitVec.ofNat 64 ((0 : Fin 4).val * 32) = 0#64 from rfl, BitVec.add_zero]
    rw [data.1]
  · rw [pointAt_coordinate]
    rw [show BitVec.ofNat 64 ((1 : Fin 4).val * 32) = 32#64 from rfl]
    rw [data.2.1]
  · rw [pointAt_coordinate]
    rw [show BitVec.ofNat 64 ((2 : Fin 4).val * 32) = 64#64 from rfl]
    rw [data.2.2.1]
    exact coords.2.1
  · rw [PointEncode.residue, pointAt_coordinate]
    rw [show BitVec.ofNat 64 ((3 : Fin 4).val * 32) = 96#64 from rfl]
    rw [data.2.2.2]
    exact coords.2.2

theorem pointSlotStable {s t : State} {offset : Nat}
    (keep : ∀ j : Fin 4, fieldAt t (t.sp + BitVec.ofNat 64 (offset + j.val * 32)) =
      fieldAt s (s.sp + BitVec.ofNat 64 (offset + j.val * 32))) :
    pointAt t (t.sp + BitVec.ofNat 64 offset) = pointAt s (s.sp + BitVec.ofNat 64 offset) := by
  apply pointAt_of_coordinates
  intro j
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using keep j

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem PairedContext.products {profile base text scopeL scopeR rootL rootR msgL msgR extentL extentR}
    (ctx : PairedContext base text scopeL scopeR rootL rootR)
    (rL : ProductResources profile base scopeL rootL text) (rR : ProductResources profile base scopeR rootR text)
    (messageL : HashMessage rootL.mem (rootL.readReg64 .x1) (rootL.sp - 128#64) msgL extentL)
    (messageR : HashMessage rootR.mem (rootR.readReg64 .x1) (rootR.sp - 128#64) msgR extentR)
    (heldL : RootRead scopeL rootL ⟨rootL.readReg64 .x1, extentL⟩)
    (heldR : RootRead scopeR rootR ⟨rootR.readReg64 .x1, extentR⟩)
    (offset : msgL.offset = msgR.offset) (count : msgL.bytes.size = msgR.bytes.size)
    {x y z w} (decode : decodeCalls (rawEncoding rootL) = some (x,y,z,w))
    (small : ofLE (signatureS rootL) < ScalarAdd.order) :
    ∃ u v, Nonempty (StagePair ctx u v 208 (productsBound base rootL.sp msgL.bytes.size)) ∧
      Nonempty (Products rootL msgL u) ∧ Nonempty (Products rootR msgR v) := by
  obtain ⟨s, t, ⟨atScalar⟩, keyL, keyR⟩ := ctx.scalars rL.scalars rR.scalars decode small
  obtain ⟨a, b, ⟨pref⟩, pfxL, pfxR, keepL, keepR⟩ := atScalar.prefix rL.scalars.r rR.scalars.r
  obtain ⟨c, d, ⟨hashed⟩, dgL, dgR, hL, hR⟩ :=
    pref.hash rL.hash rR.hash pfxL pfxR messageL messageR heldL heldR offset count
  obtain ⟨e, f, ⟨reduced⟩, kL, kR, rKeepL, rKeepR⟩ := hashed.reduce rL.reduce rR.reduce dgL dgR
  have decodeR : decodeCalls (rawEncoding rootR) = some (x,y,z,w) := by rw [← ctx.agreement.keyBytes, decode]
  obtain ⟨affL, goodL, mathL, nL⟩ := decodedPoint decode keyL
  obtain ⟨affR, goodR, mathR, nR⟩ := decodedPoint decodeR keyR
  obtain ⟨g, h, ⟨baseProducts⟩, prodL, prodR, bpL, bpR⟩ :=
    reduced.multiply (call := .basePoint) rL.multiply rR.multiply basePointBytes_formed basePointBytes_formed
      (fun _ cur args _ => rL.basePoint.load ctx.left reduced.cursorL cur args rL.scalars)
      (fun _ cur args _ => rR.basePoint.load ctx.right reduced.cursorR cur args rR.scalars)
  have scalarL : fieldAt g (g.sp + 448#64) = ScalarReduce.reference (HashDigest rootL msgL) :=
    (bpL 448 (by decide) (.inr (by decide))).trans kL
  have scalarR : fieldAt h (h.sp + 448#64) = ScalarReduce.reference (HashDigest rootR msgR) :=
    (bpR 448 (by decide) (.inr (by decide))).trans kR
  have keyPreserved {s a c e g : State}
      (p : ∀ n, n + 32 ≤ 128 → fieldAt a (a.sp + BitVec.ofNat 64 n) = fieldAt s (s.sp + BitVec.ofNat 64 n))
      (h : ∀ n, n + 32 ≤ 128 → fieldAt c (c.sp + BitVec.ofNat 64 n) = fieldAt a (a.sp + BitVec.ofNat 64 n))
      (r : ∀ n, n + 32 ≤ 128 → fieldAt e (e.sp + BitVec.ofNat 64 n) = fieldAt c (c.sp + BitVec.ofNat 64 n))
      (b : ∀ n, 1216 + n + 32 ≤ 1920 → (n + 32 ≤ 128 ∨ 128 + 128 ≤ n) →
        fieldAt g (g.sp + BitVec.ofNat 64 n) = fieldAt e (e.sp + BitVec.ofNat 64 n)) :
      pointAt g g.sp = pointAt s s.sp := by
    have same : pointAt g (g.sp + BitVec.ofNat 64 0) = pointAt s (s.sp + BitVec.ofNat 64 0) := by
      apply pointSlotStable
      intro i
      have fit : 0 + i.val * 32 + 32 ≤ 128 := by omega
      exact (b _ (by omega) (.inl fit)).trans ((r _ fit).trans ((h _ fit).trans (p _ fit)))
    simpa using same
  have gp := keyPreserved keepL hL rKeepL bpL
  have hp := keyPreserved keepR hR rKeepR bpR
  obtain ⟨u, v, ⟨final⟩, keyProdL, keyProdR, kpL, kpR⟩ :=
    baseProducts.multiply (call := .publicKey) rL.multiply rR.multiply goodL goodR
      (fun _ cur args same => loadKey ctx.left baseProducts.cursorL cur args same scalarL gp goodL)
      (fun _ cur args same => loadKey ctx.right baseProducts.cursorR cur args same scalarR hp goodR)
  have basePreserved {s t : State}
      (keep : ∀ n, 1216 + n + 32 ≤ 1920 → (n + 32 ≤ 256 ∨ 256 + 128 ≤ n) →
        fieldAt t (t.sp + BitVec.ofNat 64 n) = fieldAt s (s.sp + BitVec.ofNat 64 n)) :
      pointAt t (t.sp + 128#64) = pointAt s (s.sp + 128#64) := by
    apply pointSlotStable
    intro i
    exact keep _ (by omega) (.inl (by omega))
  have leftProduct : Result (signatureS rootL) basePointBytes (pointAt u (u.sp + 128#64)) basePointBytes_formed := by
    rw [basePreserved kpL]
    exact prodL
  have rightProduct : Result (signatureS rootR) basePointBytes (pointAt v (v.sp + 128#64)) basePointBytes_formed := by
    rw [basePreserved kpR]
    exact prodR
  let vl : Products rootL msgL u := ⟨affL, pointAt s s.sp, goodL, mathL, nL, leftProduct, keyProdL⟩
  let vr : Products rootR msgR v := ⟨affR, pointAt t t.sp, goodR, mathR, nR, rightProduct, keyProdR⟩
  have bound : final.events.length ≤ productsBound base rootL.sp msgL.bytes.size := by
    have cost := final.bound
    simp only [stageSetup, MultiplyCall.stage, List.length_cons, List.length_nil, Nat.reduceAdd] at cost
    unfold productsBound
    omega
  exact ⟨u, v, ⟨⟨final.events, final.left, final.right, final.cursorL, final.cursorR, bound⟩⟩, ⟨vl⟩, ⟨vr⟩⟩

end Crypto.Ed25519.Verify.ARM64
