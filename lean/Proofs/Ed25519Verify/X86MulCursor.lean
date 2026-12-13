import Proofs.Ed25519Verify.X86PointData
import Proofs.Ed25519Verify.X86RootReduce

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Native (Replay)

structure MulCursorResult {profile base scope root s seen} (a : EntryInput profile base scope root)
    (slot : MultiplySlot) (cursor : Cursor base root scope seen s slot.stage.start)
    (formed : WellFormed (pointAt (slot.stage.entry s) (slot.source base s).base))
    (events : List Event) (out : Cpu) : Prop where
  cursor : Cursor base root scope (seen ++ events) out (slot.stage.site + 5)
  math : PointMul.Result (fieldAt (slot.stage.entry s) (slot.scalar s).base)
    (pointAt (slot.stage.entry s) (slot.source base s).base) (mulResultPoint slot out) formed
  keeps : ∀ p, ¬(regionSlice (frame root) 1168 8).Contains p →
    ¬(regionSlice (frame root) 8 1160).Contains p →
    ¬(regionSlice (frame root) (1176 + slot.dest) 128).Contains p →
    out.mem.read p = s.mem.read p

theorem MulCursorResult.keepsSlice {profile base scope root s seen slot c cursor formed events out}
    (r : @MulCursorResult profile base scope root s seen c slot cursor formed events out)
    (off len : Nat) (start : 1176 ≤ off) (bound : off+len ≤ 1840)
    (apart : (regionSlice (frame root) (1176+slot.dest) 128).Disjoint
      (regionSlice (frame root) off len)) : KeepsSlice s out (regionSlice (frame root) off len) := by
  intro p hit
  exact r.keeps p
    (fun h => regionSlices_disjoint _ 1168 8 off len c.frameValid start bound p ⟨h, hit⟩)
    (fun h => regionSlices_disjoint _ 8 1160 off len c.frameValid (by omega) bound p ⟨h, hit⟩)
    (fun h => apart p ⟨h, hit⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
attribute [local irreducible] PointMul.Result fieldAt pointAt in
theorem EntryInput.multiplyCursor {profile base scope root other s t seen} (slot : MultiplySlot)
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (l : Cursor base root scope seen s slot.stage.start) (r : Cursor base other scope seen t slot.stage.start)
    (ls : WellFormed (pointAt (slot.stage.entry s) (slot.source base s).base))
    (rs : WellFormed (pointAt (slot.stage.entry t) (slot.source base t).base))
    (sp : root.regs.get .rsp = other.regs.get .rsp) (sig : root.regs.get .rdx = other.regs.get .rdx) :
    ∃ s' t' next, MulCursorResult a slot l ls next s' ∧ MulCursorResult b slot r rs next t' ∧
      next.length ≤ 878695 := by
  have same := l.regs.stack.trans (sp ▸ r.regs.stack.symm)
  have signature := l.regs.signature.trans (sig ▸ r.regs.signature.symm)
  obtain ⟨s', t', events, left, right, count, al, br⟩ :=
    multiply_pair (a.multiplyStage slot l ls) (b.multiplyStage slot r rs) same signature
  have consume {root before out} (c : EntryInput profile base scope root)
      (cursor : Cursor base root scope seen before slot.stage.start)
      (f : WellFormed (pointAt (slot.stage.entry before) (slot.source base before).base))
      (path : Crypto.Ed25519.Sign.X86_64.Replay scope (slot.stage.entry before) events out)
      (done : MultiplyCompleted (c.multiplyStage slot cursor f) out) :
      MulCursorResult c slot cursor f (slot.stage.trace base (before.regs.get .rsp) ++ events) out := by
    have returned := c.returnedChild cursor (c.multiplyTarget slot) path done.pc done.result.live
      done.stack done.saved 8 1160 (1176+slot.dest) 128 (by decide) (by cases slot <;> decide) done.frame
    exact ⟨returned.1, done.math, returned.2⟩
  have one := consume a l ls left al
  have two := consume b r rs right br
  rw [← same] at two
  refine ⟨_, _, _, one, two, ?_⟩
  have setupCount : (slot.stage.trace base (s.regs.get .rsp)).length = 4 := by cases slot <;> rfl
  rw [List.length_append, setupCount]
  omega

end Crypto.Ed25519.Verify.X86_64
