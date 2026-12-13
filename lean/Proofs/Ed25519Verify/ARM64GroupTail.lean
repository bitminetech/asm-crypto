import Proofs.Ed25519Verify.ARM64ChildImages
import Proofs.Ed25519Verify.ARM64PairedProgress
import Proofs.Ed25519Verify.ARM64Comparison

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointEncode (WellFormed fields reference)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt input rightInput output)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)

private theorem addArgs {base before entry} (d : ChildArgs .add base before entry) :
    entry.readReg64 .x0 = entry.sp + 128#64 ∧ entry.readReg64 .x1 = entry.sp + 256#64 ∧
      entry.readReg64 .x2 = entry.sp + 384#64 ∧ entry.readReg64 .lr = base + 300#64 := by
  have a := congrArg Prod.fst d.regs
  have b := congrArg (fun v => v.2.1) d.regs
  have c := congrArg (fun v => v.2.2) d.regs
  exact ⟨a.trans (congrArg (· + 128#64) d.sp.symm), b.trans (congrArg (· + 256#64) d.sp.symm),
    c.trans (congrArg (· + 384#64) d.sp.symm), d.link⟩

private theorem encodeArgs {base before entry} (d : ChildArgs .encode base before entry) :
    entry.readReg64 .x0 = entry.sp + 384#64 ∧ entry.readReg64 .x1 = entry.sp ∧
    entry.readReg64 .lr = base + 312#64 := by
  have a := congrArg Prod.fst d.regs
  have b := congrArg (fun v => v.2.1) d.regs
  exact ⟨a.trans (congrArg (· + 384#64) d.sp.symm), b.trans d.sp.symm, d.link⟩

private theorem keptPoint {base scope root s t a b}
    (x : RootCursor base scope root s a) (y : RootCursor base scope root t b)
    (privateStack : ∀ p, (localFrame root.sp).Contains p → scope.exclusive p)
    (same : SameCellsOn scope.protected s.mem t.mem)
    (n : Nat) (fit : 1216 + n + 128 ≤ 1920) :
    pointAt t (t.sp + BitVec.ofNat 64 n) = pointAt s (s.sp + BitVec.ofNat 64 n) := by
  rw [y.sameStack x]
  apply Vector.ext
  intro i hi
  simp only [pointAt, Vector.getElem_ofFn]
  have valid : (slot s n 128).Valid := rootSlice x.sp n 128 ▸ (x.stack.slice _ _ fit).1
  let p := s.sp + BitVec.ofNat 64 n + BitVec.ofNat 64 i
  have inSlot : (slot s n 128).Contains p := caller_region_contains_offset _ valid i hi
  change UInt8.ofBitVec (t.mem.read8 p) = UInt8.ofBitVec (s.mem.read8 p)
  unfold Memory.read8
  rw [same p (x.slotProtected fit privateStack p inSlot)]

def slotSum (s : State) :=
  Crypto.Ed25519.PublicKey.add (fields (pointAt s (s.sp + 128#64))).point
    (fields (pointAt s (s.sp + 256#64))).point

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2700000 in
theorem StagePair.addPoints {base text scopeL scopeR rootL rootR s t limit}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t 284 limit)
    (imgL : AddImages base text rootL.mem) (imgR : AddImages base text rootR.mem)
    (la : WellFormed (pointAt s (s.sp + 128#64))) (lb : WellFormed (pointAt s (s.sp + 256#64)))
    (ra : WellFormed (pointAt t (t.sp + 128#64))) (rb : WellFormed (pointAt t (t.sp + 256#64))) :
    ∃ u v, Nonempty (StagePair ctx u v 300 (limit + 4 + 1695)) ∧
      WellFormed (pointAt u (u.sp + 384#64)) ∧ WellFormed (pointAt v (v.sp + 384#64)) ∧
      (fields (pointAt u (u.sp + 384#64))).point = slotSum s ∧
      (fields (pointAt v (v.sp + 384#64))).point = slotSum t := by
  obtain ⟨a, b, ⟨d⟩, argsL, argsR, sameL, sameR⟩ := p.dispatch (stage := .add) (by intro h; cases h)
  obtain ⟨a0, a1, a2, al⟩ := addArgs argsL
  obtain ⟨b0, b1, b2, bl⟩ := addArgs argsR
  have preserved {scope : BorrowScope} {root before entry : State}
      (q : PreludeInput base scope root text) (c : RootCursor base scope root before 284)
      (out : RootCursor base scope root entry 2416)
      (same : SameCellsOn scope.protected before.mem entry.mem)
      (a : entry.readReg64 .x0 = entry.sp + 128#64) (b : entry.readReg64 .x1 = entry.sp + 256#64) :
      input entry = pointAt before (before.sp + 128#64) ∧
      rightInput entry = pointAt before (before.sp + 256#64) := by
    constructor
    · change pointAt entry (entry.readReg64 .x0) = _
      rw [a]
      exact keptPoint c out q.privateStack same 128 (by decide)
    · change pointAt entry (entry.readReg64 .x1) = _
      rw [b]
      exact keptPoint c out q.privateStack same 256 (by decide)
  have dl := preserved ctx.left p.cursorL d.cursorL sameL a0 a1
  have dr := preserved ctx.right p.cursorR d.cursorR sameR b0 b1
  let left := addReady ctx.left d.cursorL (imgL.current d.cursorL ctx.left) a0 a1 a2 al (dl.1.symm ▸ la) (dl.2.symm ▸ lb)
  let right := addReady ctx.right d.cursorR (imgR.current d.cursorR ctx.right) b0 b1 b2 bl (dr.1.symm ▸ ra) (dr.2.symm ▸ rb)
  have agreement : Crypto.Ed25519.PointAdd.ARM64.SamePublic left.call right.call := by
    refine ⟨d.sameSP, ?_, ?_, ?_, al.trans bl.symm⟩
    · exact a0.trans ((congrArg (· + 128#64) d.sameSP).trans b0.symm)
    · exact a1.trans ((congrArg (· + 256#64) d.sameSP).trans b1.symm)
    · exact a2.trans ((congrArg (· + 384#64) d.sameSP).trans b2.symm)
  obtain ⟨u, v, ev, lp, rp, uc, vc, lu, rv, _, _, cost⟩ :=
    left.pair right d.cursorL d.cursorR ctx.left ctx.right agreement
      (AddReady.returnOutside ctx.left d.cursorL left a0 a1 a2) (AddReady.returnOutside ctx.right d.cursorR right b0 b1 b2)
      ctx.envL ctx.envR d.nextLeft d.nextRight ctx.fpcrL ctx.fpcrR
  have decoded {scope : BorrowScope} {root before entry result : State}
      (h : AddReady base scope root entry) (a : RootCursor base scope root entry 2416)
      (b : RootCursor base scope root result 300) (val : Added h.call result)
      (addr : entry.readReg64 .x2 = entry.sp + 384#64)
      (inputs : input entry = pointAt before (before.sp + 128#64) ∧
        rightInput entry = pointAt before (before.sp + 256#64)) :
      WellFormed (pointAt result (result.sp + 384#64)) ∧
        (fields (pointAt result (result.sp + 384#64))).point = slotSum before := by
    have dest : output h.call.cpu result = pointAt result (result.sp + 384#64) := by
      change pointAt result (h.call.cpu.readReg64 .x2) = _
      rw [h.cpu, addr, a.sameStack b]
    refine ⟨dest ▸ val.formed, ?_⟩
    have sum := val.sum
    rw [dest, h.cpu, inputs.1, inputs.2] at sum
    exact sum
  have leftVal := decoded left d.cursorL uc lu a2 dl
  have rightVal := decoded right d.cursorR vc rv b2 dr
  exact ⟨u, v, ⟨d.append lp rp uc vc cost⟩, leftVal.1, rightVal.1, leftVal.2, rightVal.2⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2700000 in
theorem StagePair.encodePoint {base text scopeL scopeR rootL rootR s t limit}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t 300 limit)
    (imgL : EncodeImages base text rootL.mem) (imgR : EncodeImages base text rootR.mem)
    (formedL : WellFormed (pointAt s (s.sp + 384#64))) (formedR : WellFormed (pointAt t (t.sp + 384#64))) :
    ∃ u v, Nonempty (StagePair ctx u v 312 (limit + 3 + Crypto.Ed25519.PointEncode.ARM64.instructionBound)) ∧
      fieldAt u u.sp = (reference (pointAt s (s.sp + 384#64))).2 ∧
      fieldAt v v.sp = (reference (pointAt t (t.sp + 384#64))).2 := by
  obtain ⟨a, b, ⟨d⟩, argsL, argsR, sameL, sameR⟩ := p.dispatch (stage := .encode) (by intro h; cases h)
  obtain ⟨a0, a1, al⟩ := encodeArgs argsL
  obtain ⟨b0, b1, bl⟩ := encodeArgs argsR
  have geometry {scope : BorrowScope} {root before entry : State}
      (q : PreludeInput base scope root text) (c : RootCursor base scope root before 300)
      (out : RootCursor base scope root entry 3376)
      (same : SameCellsOn scope.protected before.mem entry.mem)
      (a : entry.readReg64 .x0 = entry.sp + 384#64) :
      Crypto.Ed25519.PointEncode.ARM64.pointAt entry = pointAt before (before.sp + 384#64) := by
    change pointAt entry (entry.readReg64 .x0) = _
    rw [a]
    exact keptPoint c out q.privateStack same 384 (by decide)
  have la := geometry ctx.left p.cursorL d.cursorL sameL a0
  have ra := geometry ctx.right p.cursorR d.cursorR sameR b0
  let left := encodeReady ctx.left d.cursorL (imgL.current d.cursorL ctx.left) a0 a1 al (la.symm ▸ formedL)
  let right := encodeReady ctx.right d.cursorR (imgR.current d.cursorR ctx.right) b0 b1 bl (ra.symm ▸ formedR)
  have agreement : Crypto.Ed25519.PointEncode.ARM64.SamePublic left.call right.call :=
    ⟨d.sameSP, a0.trans ((congrArg (· + 384#64) d.sameSP).trans b0.symm),
      a1.trans (d.sameSP.trans b1.symm), al.trans bl.symm⟩
  obtain ⟨u, v, ev, lp, rp, uc, vc, lu, rv, _, _, cost⟩ :=
    left.pair right d.cursorL d.cursorR ctx.left ctx.right agreement
      (EncodeReady.returnOutside ctx.left d.cursorL left a0 a1) (EncodeReady.returnOutside ctx.right d.cursorR right b0 b1)
      ctx.envL ctx.envR d.nextLeft d.nextRight ctx.fpcrL ctx.fpcrR
  have encoded {scope : BorrowScope} {root before entry out : State}
      (h : EncodeReady base scope root entry)
      (a : RootCursor base scope root entry 3376) (b : RootCursor base scope root out 312)
      (val : Crypto.Ed25519.PointEncode.ARM64.ReferenceResult h.call out)
      (addr : entry.readReg64 .x1 = entry.sp)
      (input : Crypto.Ed25519.PointEncode.ARM64.pointAt entry = pointAt before (before.sp + 384#64)) :
      fieldAt out out.sp = (reference (pointAt before (before.sp + 384#64))).2 := by
    have value := val.encoding
    change fieldAt out (h.call.cpu.readReg64 .x1) = (reference (Crypto.Ed25519.PointEncode.ARM64.pointAt h.call.cpu)).2 at value
    rw [h.cpu, addr, a.sameStack b, input] at value
    exact value
  exact ⟨u, v, ⟨d.append lp rp uc vc cost⟩, encoded left d.cursorL uc lu a1 la, encoded right d.cursorR vc rv b1 ra⟩

end Crypto.Ed25519.Verify.ARM64
