import Proofs.Ed25519Verify.ARM64ChildCursor
import Proofs.Ed25519Verify.ARM64ScheduleOffset

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.Sign.ARM64.Multiply (Ownership ChildImages LinkedFootprint scheduled_pair)
open Crypto.Ed25519.PointMul.ARM64 (Invocation ActualResult SamePublic borrow stackRegion inputScalar inputPoint outputPoint)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open private multiply_slices from Proofs.Ed25519Verify.ARM64MultiplyAdmission

inductive MultiplyCall where
  | basePoint
  | publicKey

def MultiplyCall.stage : MultiplyCall → Stage
  | .basePoint => .baseMul
  | .publicKey => .keyMul

def MultiplyCall.destination : MultiplyCall → Nat
  | .basePoint => 128
  | .publicKey => 256

set_option maxRecDepth 10000 in
structure MultiplyReady (call : MultiplyCall) (base : BitVec 64) (scope : BorrowScope) (root entry : State) where
  invocation : Invocation (multiplyBase base)
  cpu : invocation.cpu = entry
  ownership : Ownership (multiplyBase base) entry scope
  privateWrites : ∀ p, (borrow (multiplyBase base) entry).exclusive p → (workArea root.sp).Contains p
  link : entry.readReg64 .lr = base + BitVec.ofNat 64 (stageSite call.stage + 4)
  destination : entry.readReg64 .x2 = entry.sp + BitVec.ofNat 64 call.destination

set_option maxRecDepth 10000 in
def multiplyReady {base scope root entry text call}
    (c : RootCursor base scope root entry 1968) (q : PreludeInput base scope root text)
    (args : MultiplyOperands entry root.sp)
    (images : ChildImages (multiplyBase base) (root.sp - 128#64) entry.mem)
    (linked : LinkedFootprint scope (multiplyBase base))
    (sourceS : ∀ p, (inputScalar entry).Contains p → scope.protected p)
    (sourceP : ∀ p, (inputPoint entry).Contains p → scope.protected p)
    (link : entry.readReg64 .lr = base + BitVec.ofNat 64 (stageSite call.stage + 4))
    (destination : entry.readReg64 .x2 = entry.sp + BitVec.ofNat 64 call.destination) :
    MultiplyReady call base scope root entry := by
  have align : (entry.readReg64 .lr).toNat % 4 = 0 := by
    have baseAligned : base.toNat % 4 = 0 := by have := q.baseAlign; omega
    rw [link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, baseAligned]
    cases call <;> decide
  have writeStack := (multiply_slices args.depth).1
  have writeDest : regionSlice (localFrame root.sp) (1216 + call.destination) 128 = outputPoint entry := by
    rw [rootSlice args.depth call.destination 128, slot, outputPoint, destination]
  have inside {offset span : Nat} (fit : offset + span ≤ 1824) (p : BitVec 64)
      (hit : (regionSlice (localFrame root.sp) offset span).Contains p) : (workArea root.sp).Contains p := by
    apply regionSlice_inside _ offset span (c.stack.slice 0 1824 (by decide)).1 fit p
    simpa [workArea, regionSlice] using hit
  refine ⟨multiply_admit c.pc c.live align args images, rfl, multiply_ownership args linked q.privateStack sourceS sourceP,
    ?_, link, destination⟩
  intro p h
  rcases h with scratch | output
  · exact inside (by decide) p (writeStack ▸ scratch)
  · exact inside (by cases call <;> decide) p (writeDest ▸ output)

set_option maxRecDepth 10000 in
theorem MultiplyReady.pair {base scopeL scopeR rootL rootR entryL entryR text call}
    (l : MultiplyReady call base scopeL rootL entryL) (r : MultiplyReady call base scopeR rootR entryR)
    (lc : RootCursor base scopeL rootL entryL 1968) (rc : RootCursor base scopeR rootR entryR 1968)
    (q : PreludeInput base scopeL rootL text) (p : PreludeInput base scopeR rootR text)
    (agree : SamePublic l.invocation r.invocation)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ a b events, Schedule envL tickL ⟨entryL, fpcrL⟩ events ⟨a, fpcrL⟩ ∧
      Schedule envR tickR ⟨entryR, fpcrR⟩ events ⟨b, fpcrR⟩ ∧
      RootCursor base scopeL rootL a (stageSite call.stage + 4) ∧
      RootCursor base scopeR rootR b (stageSite call.stage + 4) ∧
      ActualResult l.invocation a ∧ ActualResult r.invocation b ∧
      (∀ p, scopeL.protected p → ¬(borrow (multiplyBase base) entryL).exclusive p → a.mem.cells p = entryL.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(borrow (multiplyBase base) entryR).exclusive p → b.mem.cells p = entryR.mem.cells p) ∧
      events.length ≤ 847701 := by
  have oL : Ownership (multiplyBase base) l.invocation.cpu scopeL := l.cpu.symm ▸ l.ownership
  have oR : Ownership (multiplyBase base) r.invocation.cpu scopeR := r.cpu.symm ▸ r.ownership
  obtain ⟨a, b, ev, left, right, cost, la, rb, lp, rp⟩ :=
    scheduled_pair agree oL oR (shifted envL tickL) (shifted envR tickR) 0
  have lrun : Schedule envL tickL ⟨entryL, fpcrL⟩ ev ⟨a, fpcrL⟩ :=
    l.cpu ▸ Schedule.unshift_zero envL tickL (left fpcrL)
  have rrun : Schedule envR tickR ⟨entryR, fpcrR⟩ ev ⟨b, fpcrR⟩ :=
    r.cpu ▸ Schedule.unshift_zero envR tickR (right fpcrR)
  have close {scope : BorrowScope} {root entry out : State}
      {ev : List InstructionObservation} {tick fpcr} {env : BorrowEnvironment scope (fun _ => True)}
      (h : MultiplyReady call base scope root entry) (cur : RootCursor base scope root entry 1968)
      (ad : PreludeInput base scope root text) (run : Schedule env tick ⟨entry, fpcr⟩ ev ⟨out, fpcr⟩)
      (res : ActualResult h.invocation out)
      (frame : ∀ p, scope.protected p → ¬(borrow (multiplyBase base) h.invocation.cpu).exclusive p →
        out.mem.cells p = h.invocation.cpu.mem.cells p) :
      RootCursor base scope root out (stageSite call.stage + 4) := by
    have kept : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val) :=
      h.cpu ▸ res.returns.saved
    have x18 : out.readReg64 .x18 = h.invocation.cpu.readReg64 .x18 := congrFun res.abi.nonvolatile 0
    have beforeFrame : ∀ p, scope.protected p → ¬(borrow (multiplyBase base) entry).exclusive p →
      out.mem.cells p = entry.mem.cells p := h.cpu ▸ frame
    exact cur.advance ad run (res.returns.pc.trans ((congrArg (·.readReg64 .lr) h.cpu).trans h.link))
      res.returns.live (h.cpu ▸ res.abi.stack) ⟨kept 2, kept 3, kept 4, kept 5⟩
      ⟨h.cpu ▸ x18, h.cpu ▸ res.abi.vectors, h.cpu ▸ res.abi.fpsr, h.cpu ▸ res.abi.threadPointer⟩
      (fun p owned outOfWork => beforeFrame p owned (fun hit => outOfWork (h.privateWrites p hit)))
  exact ⟨a, b, ev, lrun, rrun, close l lc q lrun la lp, close r rc p rrun rb rp, la, rb,
    l.cpu ▸ lp, r.cpu ▸ rp, cost⟩

end Crypto.Ed25519.Verify.ARM64
