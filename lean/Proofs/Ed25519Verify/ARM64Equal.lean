import Proofs.Ed25519Verify.ARM64EntryInput

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.PointDecode.ARM64 (rawEncoding)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PointEncode (fields)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.Hash.ARM64 (LinkProfile)
open Crypto.Reference.Ed25519VerifyRFC (reference Result)
open EthLib.Base.ByteOrder (ofLE)

def instructionBound (base sp : BitVec 64) (n : Nat) :=
  productsBound base sp n + 61 + 4 + 1695 + 3 + Crypto.Ed25519.PointEncode.ARM64.instructionBound + 24

structure Outcome (scope : BorrowScope) (root out : State) (spec : Result) : Prop where
  returns : Returned root out spec.status.toBitVec
  flag : out.mem.read64 (root.readReg64 .x3) = match spec.valid with
    | none => root.mem.read64 (root.readReg64 .x3)
    | some v => if v then 1#64 else 0#64
  frame : ∀ p, scope.protected p → ¬(localFrame root.sp).Contains p →
    (spec.valid = none ∨ ¬(flagArea root).Contains p) → out.mem.cells p = root.mem.cells p

private theorem success {scope root out flag} (ret : Returned root out 0)
    (value : out.mem.read64 (root.readReg64 .x3) = if flag then 1#64 else 0#64)
    (keep : ∀ p, scope.protected p → ¬(localFrame root.sp).Contains p → ¬(flagArea root).Contains p →
      out.mem.cells p = root.mem.cells p) : Outcome scope root out ⟨0, some flag⟩ := by
  exact ⟨ret, value, fun p h a b => keep p h a (b.resolve_left (by simp))⟩

private theorem invalid {scope root out} (ret : Returned root out 5)
    (flag : RootWrite scope root (flagArea root))
    (keep : ∀ p, scope.protected p → ¬(localFrame root.sp).Contains p → out.mem.cells p = root.mem.cells p) :
    Outcome scope root out ⟨5, none⟩ := by
  refine ⟨ret, ?_, fun p h a _ => keep p h a⟩
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  have hit := caller_region_contains_offset (flagArea root) flag.valid i.val i.isLt
  exact keep _ (.inr (flag.owns _ hit)) (fun inside => flag.outside _ ⟨inside, hit⟩)

attribute [local irreducible] decodeCalls rawEncoding reference

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem accepted_pair {profile base scopeL scopeR s t text}
    (a : EntryInput profile base scopeL s text) (b : EntryInput profile base scopeR t text)
    (pub : SamePublic a b) {x y z w}
    (decoded : decodeCalls (rawEncoding s) = some (x,y,z,w)) (small : ofLE (signatureS s) < ScalarAdd.order)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ outL outR ev, Schedule envL tickL ⟨s, fpcrL⟩ ev ⟨outL, fpcrL⟩ ∧
      Schedule envR tickR ⟨t, fpcrR⟩ ev ⟨outR, fpcrR⟩ ∧
      Outcome scopeL s outL a.spec ∧ Outcome scopeR t outR b.spec ∧
      ev.length ≤ instructionBound base s.sp a.message.bytes.size := by
  let ctx : PairedContext base text scopeL scopeR s t :=
    ⟨a.prelude, b.prelude, pub.caller, envL, envR, tickL, tickR, fpcrL, fpcrR⟩
  obtain ⟨u, v, ⟨products⟩, ⟨left⟩, ⟨right⟩⟩ := ctx.products a.products b.products a.hashMessage b.hashMessage
    a.messageRead b.messageRead pub.offset pub.size decoded small
  obtain ⟨m, n, ⟨neg⟩, negativeL, negativeR⟩ := products.negatedProducts a.negation b.negation
  have formed {root before after : State} {msg : Crypto.Reference.ByteList}
      (p : Products root msg before) (n : NegatedProducts before after) :
      PointEncode.WellFormed (pointAt after (after.sp + 128#64)) ∧
      PointEncode.WellFormed (pointAt after (after.sp + 256#64)) := by
    obtain ⟨validL, _⟩ := p.byBase
    obtain ⟨validR, _⟩ := p.byKey
    obtain ⟨inverse, _⟩ := Crypto.Ed25519.Verify.negation_result _ _ zeroEncoding validR zeroEncoding_value n.x n.y n.z n.tCoord
    exact ⟨by rw [n.baseBytes]; exact validL, inverse⟩
  have fL := formed left negativeL
  have fR := formed right negativeR
  obtain ⟨sumL, sumR, ⟨added⟩, validL, validR, eqL, eqR⟩ :=
    neg.addPoints a.addition b.addition fL.1 fL.2 fR.1 fR.2
  obtain ⟨encL, encR, ⟨encoded⟩, bytesL, bytesR⟩ := added.encodePoint a.encoding b.encoding validL validR
  obtain ⟨outL, outR, ev, l, r, retL, retR, flagL, flagR, frameL, frameR, cost⟩ :=
    comparison_pair a.prelude b.prelude encoded.cursorL encoded.cursorR pub.caller.stack
      pub.caller.signature pub.caller.flag pub.caller.returnTo a.products.scalars.r b.products.scalars.r
      a.flag b.flag a.flagText b.flagText envL envR encoded.nextLeft encoded.nextRight fpcrL fpcrR
  have result {scope : BorrowScope} {root before negated sum enc out : State}
      (c : EntryInput profile base scope root text) (p : Products root c.message before) (n : NegatedProducts before negated)
      (add : (fields (pointAt sum (sum.sp + 384#64))).point = slotSum negated)
      (encoding : fieldAt enc enc.sp = (PointEncode.reference (pointAt sum (sum.sp + 384#64))).2)
      (ordered : ofLE (signatureS root) < ScalarAdd.order)
      (ret : Returned root out 0)
      (valid : out.mem.read64 (root.readReg64 .x3) =
        if fieldAt enc enc.sp = fieldAt root (root.readReg64 .x2) then 1#64 else 0#64)
      (frame : ∀ p, scope.protected p → ¬(localFrame root.sp).Contains p → ¬(flagArea root).Contains p →
        out.mem.cells p = root.mem.cells p) : Outcome scope root out c.spec := by
    unfold slotSum at add
    rw [n.baseBytes] at add
    have correct := Crypto.Ed25519.Verify.accepted_composition (rawEncoding root) (signatureR root) (signatureS root)
      c.message.bytes p.affine p.point (pointAt before (before.sp + 128#64)) (pointAt before (before.sp + 256#64))
      (pointAt negated (negated.sp + 256#64)) (pointAt sum (sum.sp + 384#64)) p.valid
      (HashDigest root c.message) (ScalarReduce.reference (HashDigest root c.message)) zeroEncoding p.key p.normalized
      ordered rfl rfl p.byBase p.byKey zeroEncoding_value n.x n.y n.z n.tCoord add
    have asSpec : c.spec = ⟨0, some (decide (fieldAt enc enc.sp = signatureR root))⟩ := by
      rw [encoding]
      exact correct
    rw [asSpec]
    exact success ret (by simpa only [decide_eq_true_eq] using valid) frame
  have smallR : ofLE (signatureS t) < ScalarAdd.order := by rw [← pub.caller.scalar]; exact small
  refine ⟨outL, outR, _, encoded.left.append l, encoded.right.append r,
    result a left negativeL eqL bytesL small retL flagL frameL,
    result b right negativeR eqR bytesR smallR retR flagR frameR, ?_⟩
  simp only [List.length_append, instructionBound]
  have steps := encoded.bound
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem equal {profile base scopeL scopeR s t text}
    (a : EntryInput profile base scopeL s text) (b : EntryInput profile base scopeR t text) (pub : SamePublic a b)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ outL outR ev, Schedule envL tickL ⟨s, fpcrL⟩ ev ⟨outL, fpcrL⟩ ∧
      Schedule envR tickR ⟨t, fpcrR⟩ ev ⟨outR, fpcrR⟩ ∧
      Outcome scopeL s outL a.spec ∧ Outcome scopeR t outR b.spec ∧
      ev.length ≤ instructionBound base s.sp a.message.bytes.size := by
  cases hd : decodeCalls (rawEncoding s) with
  | none =>
    obtain ⟨outL, outR, ev, left, right, retL, retR, keepL, keepR, count⟩ :=
      invalidKey_pair a.prelude b.prelude pub.caller.stack pub.caller.key pub.caller.returnTo pub.caller.keyBytes hd
        envL envR tickL tickR fpcrL fpcrR
    have absent : Crypto.Ed25519.PointDecode.reference (rawEncoding s) = none := by
      have h := PointDecode.decodeCalls_value (rawEncoding s)
      rw [hd] at h
      exact h.symm
    have refL : a.spec = ⟨5, none⟩ := by
      unfold EntryInput.spec reference
      rw [Crypto.Ed25519.Verify.decode_rejected absent]
    have refR : b.spec = ⟨5, none⟩ := by
      unfold EntryInput.spec reference
      rw [← pub.caller.keyBytes, Crypto.Ed25519.Verify.decode_rejected absent]
    refine ⟨outL, outR, ev, left, right, refL.symm ▸ invalid retL a.flag keepL, refR.symm ▸ invalid retR b.flag keepR, ?_⟩
    unfold instructionBound productsBound
    omega
  | some decoded =>
    obtain ⟨x, y, z, w⟩ := decoded
    by_cases small : ofLE (signatureS s) < ScalarAdd.order
    · exact accepted_pair a b pub hd small envL envR tickL tickR fpcrL fpcrR
    · have order := Nat.le_of_not_gt small
      obtain ⟨outL, outR, ev, left, right, retL, retR, flagL, flagR, keepL, keepR, count⟩ :=
        scalarReject_pair a.prelude b.prelude a.products.scalars b.products.scalars pub.caller hd order
          a.flag b.flag a.flagText b.flagText envL envR tickL tickR fpcrL fpcrR
      have h := PointDecode.decodeCalls_value (rawEncoding s)
      rw [hd, Option.map_some] at h
      have decodePresent : (Crypto.Reference.Ed25519VerifyRFC.decode (rawEncoding s)).isSome = true := by
        have sound := PointDecode.reference_sound h.symm
        unfold Crypto.Reference.Ed25519VerifyRFC.decode Crypto.Reference.Ed25519VerifyRFC.affine
        rw [h.symm]
        simp only [Option.bind_some, dif_pos sound.2.2.2.2, Option.isSome_some]
      have ref {root : State} {scope : BorrowScope} (c : EntryInput profile base scope root text)
          (key : rawEncoding root = rawEncoding s) (scalar : signatureS root = signatureS s) :
          c.spec = ⟨0, some false⟩ := by
        unfold EntryInput.spec
        rw [key, scalar, Crypto.Ed25519.Verify.reference_comparison]
        cases e : Crypto.Reference.Ed25519VerifyRFC.decode (rawEncoding s) with
        | none => simp [e] at decodePresent
        | some k => simp only [if_pos order]
      have refL := ref a rfl rfl
      have refR := ref b pub.caller.keyBytes.symm pub.caller.scalar.symm
      refine ⟨outL, outR, ev, left, right, refL.symm ▸ success (flag := false) retL flagL keepL,
        refR.symm ▸ success (flag := false) retR flagR keepR, ?_⟩
      unfold instructionBound productsBound
      omega

#print axioms equal

end Crypto.Ed25519.Verify.ARM64
