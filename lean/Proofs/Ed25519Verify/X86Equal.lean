import Proofs.Ed25519Verify.X86AcceptedPrefix
import Proofs.Ed25519Verify.X86FinalChildren
import Proofs.Ed25519Verify.X86FinishPair

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.PointDecode.X86_64 (inputBytes)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointAdd.X86_64 (input rightInput pointAt)
open EthLib.Base.ByteOrder (ofLE)
open Native (Replay Schedule platformState)

def instructionBound (size : Nat) :=
  prefixBound size + 1757390 + 66 + 1776 + PointEncode.X86_64.instructionBound + 3 + 24

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
attribute [local irreducible] PointMul.Result pointAt fieldAt PointEncode.fields PointEncode.reference in
theorem accepted_pair {profile base scope root other} {a : EntryInput profile base scope root}
    {b : EntryInput profile base scope other} (pub : SamePublic a b) {words : ArgPoint}
    (decoded : decodeCalls (inputBytes root) = some words)
    (small : ofLE (signatureS root) < ScalarAdd.order) : PairedSerial a b (instructionBound a.message.bytes.size) := by
  obtain ⟨s₀, t₀, e₀, lp, rp, keyL, keyR, kl, kr, cost₀⟩ := a.acceptedPrefix b pub decoded small
  obtain ⟨affL, formedL, specL, valueL⟩ := keyL.key
  obtain ⟨affR, formedR, specR, valueR⟩ := keyR.key
  obtain ⟨s₁, t₁, e₁, lm, rm, cost₁⟩ := EntryInput.multiplyBoth a b lp rp formedL formedR kl kr pub.stack pub.signature
  obtain ⟨s₂, t₂, e₂, ln, rn, cost₂⟩ := a.negateBoth b lm.cursor rm.cursor pub
  have admit {root reduced product neg} {front em en : List Event} (c : EntryInput profile base scope root)
      {form : WellFormed (stackPoint reduced 0)}
      (products : @BothProducts profile base scope root reduced front c form em product)
      (negation : @NegatedPoint base root scope product (front ++ em) en neg) :
      WellFormed (input (Stage.add.entry neg)) ∧ WellFormed (rightInput (Stage.add.entry neg)) := by
    have fResult := products.baseProduct
    unfold PointMul.Result at fResult
    obtain ⟨f, _⟩ := fResult
    have gResult := products.keyProduct
    unfold PointMul.Result at gResult
    obtain ⟨g, _⟩ := gResult
    obtain ⟨ng, _⟩ := negation_result _ _ zeroEncoding g zeroEncoding_value
      negation.x negation.y negation.z negation.t
    have operands := c.addOperands negation.cursor
    change input (Stage.add.entry neg) = stackPoint neg 128 ∧
      rightInput (Stage.add.entry neg) = stackPoint neg 256 at operands
    exact ⟨(operands.1.trans negation.basePoint).symm ▸ f, operands.2.symm ▸ ng⟩
  have lArgs := admit a lm ln
  have rArgs := admit b rm rn
  obtain ⟨s₃, t₃, e₃, la, ra, cost₃⟩ :=
    a.addCursor b ln.cursor rn.cursor lArgs.1 lArgs.2 rArgs.1 rArgs.2 pub.stack
  obtain ⟨s₄, t₄, e₄, le, re, cost₄, encL, encR⟩ :=
    a.encodeCursor b la.cursor ra.cursor la.formed ra.formed pub.stack
  have math {root reduced product neg sum out} {front em en es : List Event}
      (c : EntryInput profile base scope root) (aff : PointMul.Affine)
      (form : WellFormed (stackPoint reduced 0))
      (key : Reference.Ed25519VerifyRFC.decode (inputBytes root) = some aff)
      (val : PointMul.normalize (stackPoint reduced 0) form = aff)
      (order : ofLE (signatureS root) < ScalarAdd.order)
      (products : @BothProducts profile base scope root reduced front c form em product)
      (negation : @NegatedPoint base root scope product (front ++ em) en neg)
      (addition : @AdditionCursor base root scope (front ++ em ++ en) neg es sum)
      (encoding : fieldAt out (out.regs.get .rsp) = (PointEncode.reference (accumulator sum)).2) :
      expected c = ⟨0, some (decide (fieldAt out (out.regs.get .rsp) = signatureR root))⟩ := by
    have add := addition.sum
    change (PointEncode.fields (accumulator sum)).point =
      PublicKey.add (PointEncode.fields (stackPoint neg 128)).point (PointEncode.fields (stackPoint neg 256)).point at add
    rw [negation.basePoint] at add
    have result := accepted_composition (inputBytes root) (signatureR root) (signatureS root) c.message.bytes
      aff (stackPoint reduced 0) (stackPoint product 128) (stackPoint product 256) (stackPoint neg 256)
      (accumulator sum) form (hashDigest c) (reducedDigest c) zeroEncoding
      key val order rfl rfl products.baseProduct products.keyProduct zeroEncoding_value
      negation.x negation.y negation.z negation.t add
    rw [encoding]
    exact result
  have ml := math a affL formedL specL valueL small lm ln la encL
  have mr := math b affR formedR specR valueR (pub.scalarBytes ▸ small) rm rn ra encR
  obtain ⟨e₅, ls, rs, cost₅, lres, rres⟩ := a.finishPair b le re pub ml mr
  refine ⟨⟨_, _, _, le.replay.append ls, re.replay.append rs, lres, rres, ?_⟩⟩
  simp only [List.length_append]
  unfold instructionBound
  omega

theorem equal_serial {profile base scope root other} (a : EntryInput profile base scope root)
    (b : EntryInput profile base scope other) (pub : SamePublic a b) :
    PairedSerial a b (instructionBound a.message.bytes.size) := by
  have widen {n : Nat} (paired : PairedSerial a b n) (fit : n ≤ instructionBound a.message.bytes.size) :
      PairedSerial a b (instructionBound a.message.bytes.size) := by
    obtain ⟨l, r, events, lp, rp, lr, rr, count⟩ := paired.result
    exact ⟨⟨l, r, events, lp, rp, lr, rr, count.trans fit⟩⟩
  cases decoded : decodeCalls (inputBytes root) with
  | none =>
    apply widen (invalidKey_pair pub decoded)
    unfold instructionBound prefixBound decodeBound
    omega
  | some words =>
    by_cases small : ofLE (signatureS root) < ScalarAdd.order
    · exact accepted_pair pub decoded small
    · apply widen (noncanonical_pair pub decoded (Nat.le_of_not_gt small))
      unfold instructionBound prefixBound decodeBound
      omega

/-- Actual linked verifier execution under two independently chosen preserving environments. -/
theorem equal {profile base scope root other} (a : EntryInput profile base scope root)
    (b : EntryInput profile base scope other) (publicInputs : SamePublic a b)
    (ea eb : Environment scope) :
    ∃ l r events, Schedule ea 0 root events l ∧ Schedule eb 0 other events r ∧
      Returned root l (expected a).status.toBitVec ∧ Returned other r (expected b).status.toBitVec ∧
      l.mem.readSize .q (root.regs.get .rcx) = flagWord root (expected a) ∧
      r.mem.readSize .q (other.regs.get .rcx) = flagWord other (expected b) ∧
      platformState l = platformState root ∧ platformState r = platformState other ∧
      (∀ p, scope.protected p → ¬(flagRegion root).Contains p → ¬(frame root).Contains p →
        l.mem.read p = root.mem.read p) ∧
      (∀ p, scope.protected p → ¬(flagRegion other).Contains p → ¬(frame other).Contains p →
        r.mem.read p = other.mem.read p) ∧ events.length ≤ instructionBound a.message.bytes.size :=
  (equal_serial a b publicInputs).scheduled ea eb

#print axioms equal_serial
#print axioms equal

end Crypto.Ed25519.Verify.X86_64
