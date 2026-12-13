import Proofs.Ed25519Verify.ARM64ScalarCursor
import Proofs.Ed25519Verify.ARM64FlagReturn
import Proofs.Ed25519Verify.ChildComposition

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.PointDecode.ARM64 (rawEncoding)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open EthLib.Base.ByteOrder (ofLE)

structure RootScalars (base : BitVec 64) (scope : BorrowScope) (root : State) : Prop where
  signature : RootRead scope root ⟨root.readReg64 .x2, 64⟩
  order : RootRead scope root ⟨orderLiteral base, 32⟩
  literal : ofLE (fieldAt root (orderLiteral base)) = ScalarAdd.order

theorem RootScalars.r {base scope root} (data : RootScalars base scope root) :
    RootRead scope root ⟨root.readReg64 .x2, 32⟩ := by
  have area := data.signature.slice 0 32 (by change 0 + 32 ≤ 64; decide)
  simpa [Crypto.HMACSHA256.regionSlice] using area

theorem RootScalars.s {base scope root} (data : RootScalars base scope root) :
    RootRead scope root ⟨root.readReg64 .x2 + 32#64, 32⟩ := by
  exact data.signature.slice 32 32 (by change 32 + 32 ≤ 64; decide)

structure EntryPublic (s t : State) : Prop where
  stack : s.sp = t.sp
  key : s.readReg64 .x0 = t.readReg64 .x0
  message : s.readReg64 .x1 = t.readReg64 .x1
  signature : s.readReg64 .x2 = t.readReg64 .x2
  flag : s.readReg64 .x3 = t.readReg64 .x3
  returnTo : s.readReg64 .lr = t.readReg64 .lr
  keyBytes : rawEncoding s = rawEncoding t
  scalar : signatureS s = signatureS t

private theorem acceptedStatus {base scope root state x y z w}
    (k : KeyReturn base scope root state (decodeCalls (rawEncoding root)))
    (decoded : decodeCalls (rawEncoding root) = some (x, y, z, w)) :
    (state.readReg64 .x0 == 0) = true := by
  have eq : state.readReg64 .x0 = 0 := by
    simpa only [decoded, Option.isSome_some, if_true] using k.status
  exact beq_iff_eq.mpr eq

attribute [local irreducible] decodeCalls rawEncoding in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
theorem scalar_pair {base scopeL scopeR s t text x y z w}
    (q : PreludeInput base scopeL s text) (r : PreludeInput base scopeR t text)
    (a : RootScalars base scopeL s) (b : RootScalars base scopeR t)
    (agreement : EntryPublic s t) (decoded : decodeCalls (rawEncoding s) = some (x,y,z,w))
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ u v ev, Schedule envL tickL ⟨s, fpcrL⟩ ev ⟨u, fpcrL⟩ ∧
      Schedule envR tickR ⟨t, fpcrR⟩ ev ⟨v, fpcrR⟩ ∧
      RootCursor base scopeL s u (if ofLE (signatureS s) < ScalarAdd.order then 112 else 376) ∧
      RootCursor base scopeR t v (if ofLE (signatureS s) < ScalarAdd.order then 112 else 376) ∧
      (fieldAt u u.sp = x ∧ fieldAt u (u.sp + 32#64) = y ∧
        fieldAt u (u.sp + 64#64) = z ∧ fieldAt u (u.sp + 96#64) = w) ∧
      (fieldAt v v.sp = x ∧ fieldAt v (v.sp + 32#64) = y ∧
        fieldAt v (v.sp + 64#64) = z ∧ fieldAt v (v.sp + 96#64) = w) ∧
      ev.length ≤ (preludeTrace base s.sp).length + Crypto.Ed25519.PointDecode.ARM64.instructionBound + 11 := by
  obtain ⟨l, h, e, lp, rp, lk, rk, cost⟩ :=
    decode_pair q r agreement.stack agreement.key agreement.keyBytes envL envR tickL tickR fpcrL fpcrR
  have decR : decodeCalls (rawEncoding t) = some (x,y,z,w) := (congrArg decodeCalls agreement.keyBytes).symm.trans decoded
  have lgood := acceptedStatus lk decoded
  have rgood := acceptedStatus rk decR
  obtain ⟨l', lGate, lc, _, keepL⟩ := keyGate_scheduled q lk.cursor envL (tickL + e.length) fpcrL
  obtain ⟨h', rGate, rc, _, keepR⟩ := keyGate_scheduled r rk.cursor envR (tickR + e.length) fpcrR
  rw [lgood] at lGate lc
  rw [rgood] at rGate rc
  have stack : l.sp = h.sp := lk.cursor.sp.trans ((congrArg (· - 704#64) agreement.stack).trans rk.cursor.sp.symm)
  have stack' : l'.sp = h'.sp := lc.sp.trans ((congrArg (· - 704#64) agreement.stack).trans rc.sp.symm)
  rw [← stack] at rGate
  obtain ⟨u, lScalar, uc, stableL⟩ := scalar_scheduled q lc a.s a.order a.literal
    envL (tickL + (e ++ keyTrace base l.sp true).length) fpcrL
  obtain ⟨v, rScalar, vc, stableR⟩ := scalar_scheduled r rc b.s b.order b.literal
    envR (tickR + (e ++ keyTrace base l.sp true).length) fpcrR
  rw [← stack', ← agreement.signature, ← agreement.scalar] at rScalar
  rw [← agreement.scalar] at vc
  have kept {scope : BorrowScope} {root decodedAt gated out : State}
      (q : PreludeInput base scope root text) (d : RootCursor base scope root decodedAt 60)
      (localCursor : RootCursor base scope root out (if decide (ofLE (signatureS s) < ScalarAdd.order) then 112 else 376))
      (gateKept : ∀ p, scope.protected p → gated.mem.cells p = decodedAt.mem.cells p)
      (scalarKept : ∀ p, scope.protected p → out.mem.cells p = gated.mem.cells p)
      (off : Nat) (fit : off + 32 ≤ 128) :
      fieldAt out (out.sp + BitVec.ofNat 64 off) = fieldAt decodedAt (decodedAt.sp + BitVec.ofNat 64 off) := by
    rw [localCursor.sp.trans d.sp.symm]
    apply Crypto.Ed25519.FePow.ARM64.field_eq_of_cells
    intro i
    have slice := d.stack.slice (1216 + off) 32 (by omega)
    have yes : Crypto.HMACSHA256.regionSlice (localFrame root.sp) (1216 + off) 32 =
        (⟨decodedAt.sp + BitVec.ofNat 64 off, 32⟩ : Region) := rootSlice d.sp off 32
    have valid : (⟨decodedAt.sp + BitVec.ofNat 64 off, 32⟩ : Region).Valid := yes ▸ slice.1
    have addr := caller_region_contains_offset (⟨decodedAt.sp + BitVec.ofNat 64 off, 32⟩ : Region) valid i.val i.isLt
    have held : scope.protected (decodedAt.sp + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) :=
      .inr (q.privateStack _ (slice.2.1 _ (yes ▸ addr)))
    exact (scalarKept _ held).trans (gateKept _ held)
  have leftPoint := lk.key x y z w decoded
  have rightPoint := rk.key x y z w decR
  refine ⟨u, v, _, (lp.append lGate).append lScalar, (rp.append rGate).append rScalar,
    by simpa only [decide_eq_true_eq] using uc, by simpa only [decide_eq_true_eq] using vc, ?_, ?_, ?_⟩
  · have first := kept q lk.cursor uc keepL stableL 0 (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
    exact ⟨first.trans leftPoint.1,
      (kept q lk.cursor uc keepL stableL 32 (by decide)).trans leftPoint.2.1,
      (kept q lk.cursor uc keepL stableL 64 (by decide)).trans leftPoint.2.2.1,
      (kept q lk.cursor uc keepL stableL 96 (by decide)).trans leftPoint.2.2.2⟩
  · have first := kept r rk.cursor vc keepR stableR 0 (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
    exact ⟨first.trans rightPoint.1,
      (kept r rk.cursor vc keepR stableR 32 (by decide)).trans rightPoint.2.1,
      (kept r rk.cursor vc keepR stableR 64 (by decide)).trans rightPoint.2.2.1,
      (kept r rk.cursor vc keepR stableR 96 (by decide)).trans rightPoint.2.2.2⟩
  · simp only [List.length_append, scalarTrace, keyTrace, if_true, List.length_cons, List.length_nil]
    omega

attribute [local irreducible] decodeCalls rawEncoding in
theorem scalarReject_pair {base scopeL scopeR s t text x y z w}
    (q : PreludeInput base scopeL s text) (r : PreludeInput base scopeR t text)
    (a : RootScalars base scopeL s) (b : RootScalars base scopeR t)
    (agreement : EntryPublic s t) (decoded : decodeCalls (rawEncoding s) = some (x,y,z,w))
    (large : ScalarAdd.order ≤ ofLE (signatureS s))
    (flagL : RootWrite scopeL s (flagArea s)) (flagR : RootWrite scopeR t (flagArea t))
    (apartL : (flagArea s).Disjoint text) (apartR : (flagArea t).Disjoint text)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ outL outR ev, Schedule envL tickL ⟨s, fpcrL⟩ ev ⟨outL, fpcrL⟩ ∧
      Schedule envR tickR ⟨t, fpcrR⟩ ev ⟨outR, fpcrR⟩ ∧
      Returned s outL 0 ∧ Returned t outR 0 ∧
      outL.mem.read64 (s.readReg64 .x3) = 0 ∧ outR.mem.read64 (t.readReg64 .x3) = 0 ∧
      (∀ p, scopeL.protected p → ¬(localFrame s.sp).Contains p → ¬(flagArea s).Contains p →
        outL.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(localFrame t.sp).Contains p → ¬(flagArea t).Contains p →
        outR.mem.cells p = t.mem.cells p) ∧
      ev.length ≤ (preludeTrace base s.sp).length + Crypto.Ed25519.PointDecode.ARM64.instructionBound + 21 := by
  obtain ⟨u, v, front, lp, rp, uc, vc, _, _, count⟩ :=
    scalar_pair q r a b agreement decoded envL envR tickL tickR fpcrL fpcrR
  have reject := Nat.not_lt.mpr large
  rw [if_neg reject] at uc vc
  obtain ⟨a', lwrite, lw⟩ := scalarReject_scheduled q uc flagL apartL envL (tickL + front.length) fpcrL
  obtain ⟨b', rwrite, rw⟩ := scalarReject_scheduled r vc flagR apartR envR (tickR + front.length) fpcrR
  have stack : u.sp = v.sp := uc.sp.trans ((congrArg (· - 704#64) agreement.stack).trans vc.sp.symm)
  rw [← stack, ← agreement.flag] at rwrite
  let written := front ++ scalarRejectTrace base u.sp (s.readReg64 .x3)
  obtain ⟨left, lr, lAbi, lf, lk⟩ := lw.complete flagL envL (tickL + written.length) fpcrL
  obtain ⟨right, rr, rAbi, rf, rk⟩ := rw.complete flagR envR (tickR + written.length) fpcrR
  have exitPC : a'.pc = b'.pc := lw.leave.pc.trans rw.leave.pc.symm
  have exitSP : a'.sp = b'.sp :=
    lw.leave.saved.stack.trans ((congrArg (· - 704#64) agreement.stack).trans rw.leave.saved.stack.symm)
  rw [← exitPC, ← exitSP, ← agreement.returnTo] at rr
  refine ⟨left, right, _, (lp.append lwrite).append lr, (rp.append rwrite).append rr,
    lAbi, rAbi, lf, rf, lk, rk, ?_⟩
  simp only [List.length_append, scalarRejectTrace, restoreTrace, List.length_cons, List.length_nil]
  omega

end Crypto.Ed25519.Verify.ARM64
