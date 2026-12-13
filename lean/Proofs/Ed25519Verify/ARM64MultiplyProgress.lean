import Proofs.Ed25519Verify.ARM64PairedProgress
import Proofs.Ed25519Verify.ARM64MultiplyOperands

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PointMul.ARM64 (inputScalar inputPoint outputPoint scalarAt stackRegion borrow)
open Crypto.Ed25519.PointEncode (WellFormed PointBytes)
open Crypto.Ed25519.PointMul (Result ScalarBytes)
open Crypto.Ed25519.FePow.ARM64 (fieldAt field_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_valid)

theorem scalarAt_field (s : State) (p : BitVec 64) : scalarAt s p = fieldAt s p := by
  apply Vector.ext
  intro i hi
  simp only [scalarAt, Vector.getElem_ofFn]
  exact UInt8.toBitVec_inj.mp ((field_byte s p ⟨i, hi⟩).symm)

def MultiplyCall.scalar (call : MultiplyCall) (s : State) : BitVec 64 :=
  match call with
  | .basePoint => s.readReg64 .x21 + 32#64
  | .publicKey => s.sp + 448#64

def MultiplyCall.point (call : MultiplyCall) (base : BitVec 64) (s : State) : BitVec 64 :=
  match call with
  | .basePoint => base + 0x1670#64
  | .publicKey => s.sp

private theorem MultiplyCall.ordinary (call : MultiplyCall) : call.stage ≠ .decode := by
  cases call <;> intro h <;> cases h

private theorem multiplyArgs {call : MultiplyCall} {base s entry} (h : ChildArgs call.stage base s entry) :
    entry.readReg64 .x0 = call.scalar s ∧ entry.readReg64 .x1 = call.point base s ∧
      entry.readReg64 .x2 = entry.sp + BitVec.ofNat 64 call.destination := by
  have a := congrArg Prod.fst h.regs
  have b := congrArg (fun v => v.2.1) h.regs
  have c := congrArg (fun v => v.2.2) h.regs
  cases call <;> exact ⟨a, b, c.trans (congrArg (· + _) h.sp.symm)⟩

structure LoadedMultiply {base scope root entry}
    (call : MultiplyCall) (cursor : RootCursor base scope root entry 1968) (before : State)
    (scalar : ScalarBytes) (point : PointBytes) (good : WellFormed point) : Prop where
  scalarInput : MultiplyOperand cursor (inputScalar entry) call.destination
  pointInput : MultiplyOperand cursor (inputPoint entry) call.destination
  scalarValue : scalarAt entry (inputScalar entry).base = scalar
  pointValue : pointAt entry (inputPoint entry).base = point

private theorem stable {base scope root before entry out i j} {call : MultiplyCall}
    (q : ∀ p, (localFrame root.sp).Contains p → scope.exclusive p)
    (a : RootCursor base scope root before i) (b : RootCursor base scope root entry 1968)
    (c : RootCursor base scope root out j)
    (same : SameCellsOn scope.protected before.mem entry.mem)
    (keep : ∀ p, scope.protected p → ¬(borrow (multiplyBase base) entry).exclusive p →
      out.mem.cells p = entry.mem.cells p)
    (dst : entry.readReg64 .x2 = entry.sp + BitVec.ofNat 64 call.destination)
    (n : Nat) (fit : 1216 + n + 32 ≤ 1920) (away : n + 32 ≤ call.destination ∨ call.destination + 128 ≤ n) :
    fieldAt out (out.sp + BitVec.ofNat 64 n) = fieldAt before (before.sp + BitVec.ofNat 64 n) := by
  rw [c.sameStack a]
  apply field_eq_of_cells
  intro i
  let addr := before.sp + BitVec.ofNat 64 n + BitVec.ofNat 64 i.val
  have valid : (slot before n 32).Valid := rootSlice a.sp n 32 ▸ (a.stack.slice _ _ fit).1
  have h : (slot before n 32).Contains addr := caller_region_contains_offset _ valid i.val i.isLt
  have inFrame : (regionSlice (localFrame root.sp) (1216 + n) 32).Contains addr := by
    rw [rootSlice a.sp n 32]
    exact h
  have owned := a.slotProtected fit q addr h
  refine (keep addr owned ?_).trans (same addr owned).symm
  let frame := stackRegion_valid root.sp 1920 a.stack.space
  rintro (localHit | outputHit)
  · have eq : regionSlice (localFrame root.sp) 0 1216 = stackRegion entry :=
      childSlice b.sp (n := 1216) (by decide)
    exact regionSlices_disjoint _ _ _ _ _ frame (by omega) (by change _ ≤ 1920; omega) addr ⟨eq ▸ localHit, inFrame⟩
  · have eq : regionSlice (localFrame root.sp) (1216 + call.destination) 128 = outputPoint entry := by
      rw [rootSlice b.sp call.destination 128, slot, outputPoint, dst]
    have writeHit : (regionSlice (localFrame root.sp) (1216 + call.destination) 128).Contains addr := eq ▸ outputHit
    rcases away with before | after
    · exact regionSlices_disjoint _ _ _ _ _ frame (by omega)
        (by cases call <;> change _ ≤ 1920 <;> decide) addr ⟨inFrame, writeHit⟩
    · exact regionSlices_disjoint _ _ _ _ _ frame (by omega) (by change _ ≤ 1920; omega) addr ⟨writeHit, inFrame⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem StagePair.multiply {base text scopeL scopeR rootL rootR s t limit scalarL scalarR pointL pointR} {call : MultiplyCall}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t (stageStart call.stage) limit)
    (imagesL : MultiplyText base text rootL) (imagesR : MultiplyText base text rootR)
    (goodL : WellFormed pointL) (goodR : WellFormed pointR)
    (loadL : ∀ entry, (cur : RootCursor base scopeL rootL entry 1968) → ChildArgs call.stage base s entry →
      SameCellsOn scopeL.protected s.mem entry.mem → LoadedMultiply call cur s scalarL pointL goodL)
    (loadR : ∀ entry, (cur : RootCursor base scopeR rootR entry 1968) → ChildArgs call.stage base t entry →
      SameCellsOn scopeR.protected t.mem entry.mem → LoadedMultiply call cur t scalarR pointR goodR) :
    ∃ u v, Nonempty (StagePair ctx u v (stageSite call.stage + 4)
      (limit + (stageSetup call.stage).length + 1 + 847701)) ∧
      Result scalarL pointL (pointAt u (u.sp + BitVec.ofNat 64 call.destination)) goodL ∧
      Result scalarR pointR (pointAt v (v.sp + BitVec.ofNat 64 call.destination)) goodR ∧
      (∀ n, 1216 + n + 32 ≤ 1920 → (n + 32 ≤ call.destination ∨ call.destination + 128 ≤ n) →
        fieldAt u (u.sp + BitVec.ofNat 64 n) = fieldAt s (s.sp + BitVec.ofNat 64 n)) ∧
      (∀ n, 1216 + n + 32 ≤ 1920 → (n + 32 ≤ call.destination ∨ call.destination + 128 ≤ n) →
        fieldAt v (v.sp + BitVec.ofNat 64 n) = fieldAt t (t.sp + BitVec.ofNat 64 n)) := by
  obtain ⟨a, b, ⟨d⟩, argsL, argsR, sameL, sameR⟩ := p.dispatch call.ordinary
  have target : stageTarget call.stage = 1968 := by cases call <;> rfl
  let ca : RootCursor base scopeL rootL a 1968 := target ▸ d.cursorL
  let cb : RootCursor base scopeR rootR b 1968 := target ▸ d.cursorR
  obtain ⟨al, ap, ad⟩ := multiplyArgs (call := call) argsL
  obtain ⟨bl, bp, bd⟩ := multiplyArgs (call := call) argsR
  let f := loadL a ca argsL sameL
  let g := loadR b cb argsR sameR
  let l := operandsReady ctx.left ca imagesL f.scalarInput f.pointInput (f.pointValue.symm ▸ goodL) argsL.link ad
  let r := operandsReady ctx.right cb imagesR g.scalarInput g.pointInput (g.pointValue.symm ▸ goodR) argsR.link bd
  have sameScalar : call.scalar s = call.scalar t := by
    cases call
    · exact congrArg (· + 32#64) (p.cursorL.registers.2.2.1.trans
        (ctx.agreement.signature.trans p.cursorR.registers.2.2.1.symm))
    · exact congrArg (· + 448#64) p.sameSP
  have samePoint : call.point base s = call.point base t := by
    cases call
    · rfl
    · exact p.sameSP
  have agree : Crypto.Ed25519.PointMul.ARM64.SamePublic l.invocation r.invocation :=
    ⟨d.sameSP, al.trans (sameScalar.trans bl.symm), ap.trans (samePoint.trans bp.symm),
      ad.trans ((congrArg (· + BitVec.ofNat 64 call.destination) d.sameSP).trans bd.symm),
      argsL.link.trans argsR.link.symm⟩
  obtain ⟨u, v, ev, lp, rp, uc, vc, lu, rv, fl, fr, cost⟩ :=
    l.pair r ca cb ctx.left ctx.right agree ctx.envL ctx.envR d.nextLeft d.nextRight ctx.fpcrL ctx.fpcrR
  have extract {scope : BorrowScope} {root before entry out : State} {scalar : ScalarBytes} {point : PointBytes}
      {good : WellFormed point}
      (cur : RootCursor base scope root entry 1968) (done : RootCursor base scope root out (stageSite call.stage + 4))
      (h : MultiplyReady call base scope root entry) (data : LoadedMultiply call cur before scalar point good)
      (value : Crypto.Ed25519.PointMul.ARM64.ActualResult h.invocation out) :
      Result scalar point (pointAt out (out.sp + BitVec.ofNat 64 call.destination)) good := by
    have outEq : (outputPoint h.invocation.cpu).base = out.sp + BitVec.ofNat 64 call.destination := by
      rw [h.cpu]
      exact h.destination.trans (congrArg (· + BitVec.ofNat 64 call.destination) (cur.sameStack done))
    have scalarEq : scalarAt h.invocation.cpu (inputScalar h.invocation.cpu).base = scalar := h.cpu.symm ▸ data.scalarValue
    have pointEq : pointAt h.invocation.cpu (inputPoint h.invocation.cpu).base = point := h.cpu.symm ▸ data.pointValue
    obtain ⟨formedOut, equation⟩ := value.value
    simp only [outEq] at formedOut equation
    exact ⟨formedOut, by
      rw [scalarEq] at equation
      have ref : Crypto.Ed25519.PointMul.reference scalar
        (pointAt h.invocation.cpu (inputPoint h.invocation.cpu).base) h.invocation.inputValid =
          Crypto.Ed25519.PointMul.reference scalar point good := by
        cases pointEq
        rfl
      exact equation.trans ref⟩
  exact ⟨u, v, ⟨d.append lp rp uc vc cost⟩, extract ca uc l f lu, extract cb vc r g rv,
    stable (call := call) ctx.left.privateStack p.cursorL ca uc sameL fl ad, stable (call := call) ctx.right.privateStack p.cursorR cb vc sameR fr bd⟩

end Crypto.Ed25519.Verify.ARM64
