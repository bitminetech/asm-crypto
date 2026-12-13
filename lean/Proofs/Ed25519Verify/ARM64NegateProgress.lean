import Proofs.Ed25519Verify.ARM64PairedProgress
import Proofs.Ed25519Verify.ARM64WorkingFields
import Proofs.Ed25519Verify.ARM64NegatePair
import Proofs.Ed25519Verify.ARM64TransferSchedule
import Proofs.Ed25519Verify.ARM64ChildImages
import Proofs.Ed25519Verify.ARM64Zero

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.Sub.ARM64.Standard (imageRegion Result subScope resultAddr inputs leftAddr rightAddr)
open Crypto.Ed25519.PointEncode (Encoding)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)
open private transportCode from Proofs.Ed25519Verify.ARM64ChildImages

theorem StagePair.prepareZero {base text scopeL scopeR rootL rootR s t limit}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t 208 limit) :
    ∃ u v, Nonempty (StagePair ctx u v 220 (limit + 3)) ∧
      fieldAt u (u.sp + 576#64) = zeroEncoding ∧ fieldAt v (v.sp + 576#64) = zeroEncoding ∧
      (∀ n, n + 32 ≤ 576 → fieldAt u (u.sp + BitVec.ofNat 64 n) = fieldAt s (s.sp + BitVec.ofNat 64 n)) ∧
      (∀ n, n + 32 ≤ 576 → fieldAt v (v.sp + BitVec.ofNat 64 n) = fieldAt t (t.sp + BitVec.ofNat 64 n)) := by
  obtain ⟨u, l, a, x, f⟩ := zero_scheduled ctx.left p.cursorL ctx.envL p.nextLeft ctx.fpcrL
  obtain ⟨v, r, b, y, g⟩ := zero_scheduled ctx.right p.cursorR ctx.envR p.nextRight ctx.fpcrR
  rw [← p.sameSP] at r
  have keep {scope : BorrowScope} {root before out : State} (q : PreludeInput base scope root text)
      (c : RootCursor base scope root before 208) (d : RootCursor base scope root out 220)
      (frame : ∀ p, scope.protected p → ¬(slot before 576 32).Contains p → out.mem.cells p = before.mem.cells p)
      (n : Nat) (fit : n + 32 ≤ 576) :
      fieldAt out (out.sp + BitVec.ofNat 64 n) = fieldAt before (before.sp + BitVec.ofNat 64 n) :=
    c.fieldStableOutside d q.privateStack (by omega) (by decide) frame (.inl fit)
  exact ⟨u, v, ⟨p.append l r a b (by rfl)⟩, a.sameStack p.cursorL ▸ x,
    b.sameStack p.cursorR ▸ y, keep ctx.left p.cursorL a f, keep ctx.right p.cursorR b g⟩

structure NegateImage (base : BitVec 64) (text : Region) (root : State) : Prop where
  loaded : (subtractImage (subtractBase base)).CodeLoaded root.mem
  valid : (imageRegion (subtractBase base)).Valid
  inside : ∀ p, (imageRegion (subtractBase base)).Contains p → text.Contains p

set_option maxRecDepth 14000 in
theorem NegateImage.current {base text scope root s off}
    (img : NegateImage base text root) (q : PreludeInput base scope root text)
    (c : RootCursor base scope root s off) : (subtractImage (subtractBase base)).CodeLoaded s.mem :=
  transportCode ⟨rfl, rfl⟩ img.valid img.loaded
    (fun p h => c.textCells q p (img.inside p h))

def NegateSlot.copy : NegateSlot → FieldTransfer
  | .x => .negX
  | .t => .negT

private theorem negateArgs {slot : NegateSlot} {base s entry} (h : ChildArgs slot.stage base s entry) :
    entry.readReg64 .x0 = entry.sp + 576#64 ∧
      entry.readReg64 .x1 = entry.sp + BitVec.ofNat 64 slot.source ∧ entry.readReg64 .x2 = entry.sp := by
  have a := congrArg Prod.fst h.regs
  have b := congrArg (fun v => v.2.1) h.regs
  have c := congrArg (fun v => v.2.2) h.regs
  cases slot <;>
    exact ⟨a.trans (congrArg (· + 576#64) h.sp.symm), b.trans (congrArg (· + _) h.sp.symm), c.trans h.sp.symm⟩

private theorem negateResult {child} {z : Crypto.Ed25519.Sub.ARM64.Standard.Invocation child} {out}
    (r : Result z out) :
    fieldAt out (z.cpu.readReg64 .x2) =
      Crypto.Ed25519.Sub.reference (fieldAt z.cpu (z.cpu.readReg64 .x0)) (fieldAt z.cpu (z.cpu.readReg64 .x1)) := by
  have value := r.exactRepresentative
  change ofLE (fieldAt out (z.cpu.readReg64 .x2)) =
    Crypto.Reference.Curve25519Sub.foldedDifference (ofLE (fieldAt z.cpu (z.cpu.readReg64 .x0)))
      (ofLE (fieldAt z.cpu (z.cpu.readReg64 .x1))) at value
  rw [← Crypto.Ed25519.Sub.reference_value] at value
  simpa only [toLE_ofLE] using congrArg (toLE 32) value

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem StagePair.negate {base text scopeL scopeR rootL rootR s t limit} {field : NegateSlot}
    {ctx : PairedContext base text scopeL scopeR rootL rootR}
    (p : StagePair ctx s t (stageStart field.stage) limit)
    (imgL : NegateImage base text rootL) (imgR : NegateImage base text rootR) :
    ∃ u v, Nonempty (StagePair ctx u v (field.copy.site + 16) (limit + 4 + 21 + 4)) ∧
      fieldAt u (u.sp + BitVec.ofNat 64 field.source) =
        Crypto.Ed25519.Sub.reference (fieldAt s (s.sp + 576#64)) (fieldAt s (s.sp + BitVec.ofNat 64 field.source)) ∧
      fieldAt v (v.sp + BitVec.ofNat 64 field.source) =
        Crypto.Ed25519.Sub.reference (fieldAt t (t.sp + 576#64)) (fieldAt t (t.sp + BitVec.ofNat 64 field.source)) ∧
      (∀ n, 32 ≤ n → 1216 + n + 32 ≤ 1920 → (n + 32 ≤ field.source ∨ field.source + 32 ≤ n) →
        fieldAt u (u.sp + BitVec.ofNat 64 n) = fieldAt s (s.sp + BitVec.ofNat 64 n)) ∧
      (∀ n, 32 ≤ n → 1216 + n + 32 ≤ 1920 → (n + 32 ≤ field.source ∨ field.source + 32 ≤ n) →
        fieldAt v (v.sp + BitVec.ofNat 64 n) = fieldAt t (t.sp + BitVec.ofNat 64 n)) := by
  have ordinary : field.stage ≠ .decode := by cases field <;> intro h <;> cases h
  obtain ⟨a, b, ⟨d⟩, argsL, argsR, sameL, sameR⟩ := p.dispatch ordinary
  have target : stageTarget field.stage = 5360 := by cases field <;> rfl
  let ca : RootCursor base scopeL rootL a 5360 := target ▸ d.cursorL
  let cb : RootCursor base scopeR rootR b 5360 := target ▸ d.cursorR
  obtain ⟨az, ap, ad⟩ := negateArgs (slot := field) argsL
  obtain ⟨bz, bp, bd⟩ := negateArgs (slot := field) argsR
  let l := negateReady (slot := field) ctx.left ca (imgL.current ctx.left ca) imgL.valid imgL.inside az ap ad argsL.link
  let r := negateReady (slot := field) ctx.right cb (imgR.current ctx.right cb) imgR.valid imgR.inside bz bp bd argsR.link
  have agree : PublicRegisters [0, 1, 2, 30] l.invocation.cpu r.invocation.cpu := by
    refine ⟨ca.pc.trans cb.pc.symm, d.sameSP, ?_⟩
    intro i seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with h | h | h | h <;> subst i
    · exact az.trans ((congrArg (· + 576#64) d.sameSP).trans bz.symm)
    · exact ap.trans ((congrArg (· + BitVec.ofNat 64 field.source) d.sameSP).trans bp.symm)
    · exact ad.trans (d.sameSP.trans bd.symm)
    · exact argsL.link.trans argsR.link.symm
  obtain ⟨x, y, ev, lp, rp, xc, yc, lx, ry, fl, fr, cost⟩ :=
    l.pair r ca cb ctx.left ctx.right agree ctx.envL ctx.envR d.nextLeft d.nextRight ctx.fpcrL ctx.fpcrR
  have copyPC : stageSite field.stage + 4 = field.copy.site := by cases field <;> rfl
  have copiedDst : field.copy.offset = BitVec.ofNat 64 field.source := by cases field <;> rfl
  have copyLen : (stageSetup field.stage).length = 3 := by cases field <;> rfl
  rw [copyPC] at xc yc
  let progress := d.append lp rp xc yc cost
  have copyReg (s : State) : s.readReg64 field.copy.srcReg = s.sp := by cases field <;> rfl
  have copy {scope : BorrowScope} {root state : State}
      (q : PreludeInput base scope root text) (c : RootCursor base scope root state field.copy.site)
      (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
      ∃ out, Crypto.Ed25519.Sign.ARM64.Schedule env tick ⟨state, fpcr⟩
        (transferTrace (base + BitVec.ofNat 64 field.copy.site) state.sp state.sp
          (state.sp + BitVec.ofNat 64 field.source)) ⟨out, fpcr⟩ ∧
        RootCursor base scope root out (field.copy.site + 16) ∧
        fieldAt out (out.sp + BitVec.ofNat 64 field.source) = fieldAt state state.sp ∧
        (∀ p, scope.protected p → ¬(slot state field.source 32).Contains p → out.mem.cells p = state.mem.cells p) := by
    have grant := c.stack.slice 1216 32 (by decide)
    have area : Crypto.HMACSHA256.regionSlice (localFrame root.sp) 1216 32 =
        (⟨state.readReg64 field.copy.srcReg, 32⟩ : Region) := by
      rw [rootSlice c.sp 0 32, slot, copyReg]
      simp
    obtain ⟨out, path, done, val, keep⟩ :=
      transfer_scheduled field.copy c q (area ▸ grant.1)
        (fun p h => .inr (q.privateStack p (grant.2.1 p (area ▸ h)))) (area ▸ grant.2.2.1) env tick fpcr
    rw [c.pc, copyReg, copiedDst] at path
    rw [copyReg, copiedDst, ← done.sameStack c] at val
    rw [copiedDst] at keep
    exact ⟨out, path, done, by simpa only [done.sameStack c] using val, keep⟩
  obtain ⟨u, ul, uc, valL, frameL⟩ := copy ctx.left xc ctx.envL progress.nextLeft ctx.fpcrL
  obtain ⟨v, vr, vc, valR, frameR⟩ := copy ctx.right yc ctx.envR progress.nextRight ctx.fpcrR
  rw [← progress.sameSP] at vr
  have value {scope : BorrowScope} {root before entry scratch result : State}
      (q : PreludeInput base scope root text) (beforeCursor : RootCursor base scope root before (stageStart field.stage))
      (entryCursor : RootCursor base scope root entry 5360)
      (scratchCursor : RootCursor base scope root scratch field.copy.site)
      (h : NegateReady field base scope root entry) (sub : Result h.invocation scratch)
      (z : entry.readReg64 .x0 = entry.sp + 576#64)
      (a : entry.readReg64 .x1 = entry.sp + BitVec.ofNat 64 field.source)
      (out : entry.readReg64 .x2 = entry.sp)
      (same : SameCellsOn scope.protected before.mem entry.mem)
      (copyEq : fieldAt result (result.sp + BitVec.ofNat 64 field.source) = fieldAt scratch scratch.sp) :
      fieldAt result (result.sp + BitVec.ofNat 64 field.source) =
        Crypto.Ed25519.Sub.reference (fieldAt before (before.sp + 576#64))
          (fieldAt before (before.sp + BitVec.ofNat 64 field.source)) := by
    have sourceFit : 1216 + field.source + 32 ≤ 1920 := by cases field <;> decide
    have zero := beforeCursor.fieldStable entryCursor q.privateStack (offset := 576) (by decide)
      (fun p h => (same p h).symm)
    have orig := beforeCursor.fieldStable entryCursor q.privateStack sourceFit (fun p h => (same p h).symm)
    have exactSub := negateResult sub
    rw [h.cpu, z, a, out, zero, orig, entryCursor.sameStack scratchCursor] at exactSub
    exact copyEq.trans exactSub
  have stable {scope : BorrowScope} {root before entry scratch result : State}
      (q : PreludeInput base scope root text) (c : RootCursor base scope root before (stageStart field.stage))
      (d : RootCursor base scope root entry 5360) (e : RootCursor base scope root scratch field.copy.site)
      (f : RootCursor base scope root result (field.copy.site + 16))
      (dest : entry.readReg64 .x2 = entry.sp) (dispatched : SameCellsOn scope.protected before.mem entry.mem)
      (sub : ∀ p, scope.protected p → ¬(subScope (subtractBase base) entry).exclusive p →
        scratch.mem.cells p = entry.mem.cells p)
      (copyKeep : ∀ p, scope.protected p → ¬(slot scratch field.source 32).Contains p →
        result.mem.cells p = scratch.mem.cells p)
      (n : Nat) (lo : 32 ≤ n) (fit : 1216 + n + 32 ≤ 1920)
      (skip : n + 32 ≤ field.source ∨ field.source + 32 ≤ n) :
      fieldAt result (result.sp + BitVec.ofNat 64 n) = fieldAt before (before.sp + BitVec.ofNat 64 n) := by
    have sourceFit : 1216 + field.source + 32 ≤ 1920 := by cases field <;> decide
    have fromCopy := e.fieldStableOutside f q.privateStack fit sourceFit copyKeep skip
    have fromSub := d.fieldStableOutside e q.privateStack fit (written := 0) (width := 32)
      (by decide) (fun p own away => sub p own (by simpa [subScope, Crypto.X25519.Add.scope,
        resultAddr, Crypto.X25519.Add.fieldRegion, slot, dest] using away)) (.inr (by simpa using lo))
    exact fromCopy.trans (fromSub.trans (c.fieldStable d q.privateStack fit (fun p own => (dispatched p own).symm)))
  refine ⟨u, v, ⟨?_⟩, value ctx.left p.cursorL ca xc l lx az ap ad sameL valL,
    value ctx.right p.cursorR cb yc r ry bz bp bd sameR valR,
    stable ctx.left p.cursorL ca xc uc ad sameL fl frameL, stable ctx.right p.cursorR cb yc vc bd sameR fr frameR⟩
  have last : (transferTrace (base + BitVec.ofNat 64 field.copy.site) x.sp x.sp
      (x.sp + BitVec.ofNat 64 field.source)).length ≤ 4 := by rfl
  have full := progress.append ul vr uc vc last
  simpa only [copyLen, Nat.add_assoc] using full

end Crypto.Ed25519.Verify.ARM64
