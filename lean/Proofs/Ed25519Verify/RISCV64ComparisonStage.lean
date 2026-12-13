import Proofs.Ed25519Verify.RISCV64EncodingStage
import Proofs.Ed25519Verify.RISCV64CompareRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

private theorem WorkCursor.comparePoint {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (pc : s.pc = base + 346#64) (board : ScalarBoard now) :
    ∃ next out, WorkCursor q env tick m begin
        (ev ++ (observePolyCode comparePrefix s ++ [[.fetch (base + 404#64) 4]])) next out ∧
      out.pc = base + 408#64 ∧
      out.reg 6#5 = (if fieldAt s (s.reg 2#5) = signatureR root then 1#64 else 0#64) := by
  have size : 0 + 32 ≤ (signatureArea root).bytes := by change 32 ≤ 64; decide
  let input := c.readSlice q.signature q.signatureFrame q.signatureFlag 0 32 size (by decide)
  have ptr : (regionSlice (signatureArea root) 0 32).base = s.reg 18#5 := by
    simpa only [regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, signatureArea] using c.locals.2.2.2.1.symm
  have inputArea : regionSlice (signatureArea root) 0 32 = ⟨s.reg 18#5,32⟩ := by
    change (⟨(regionSlice (signatureArea root) 0 32).base,32⟩ : Region) = _
    rw [ptr]
  have sig : fieldAt s (s.reg 18#5) = signatureR root := by
    rw [← ptr, signatureR, show root.reg 12#5 = (regionSlice (signatureArea root) 0 32).base from by
      simp only [regionSlice, signatureArea, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]]
    apply PointEncode.RISCV64.heldField (region := regionSlice (signatureArea root) 0 32) input.ram.noWrap rfl
    intro p hp
    have inFull := regionSlice_inside (signatureArea root) 0 32 q.signature.ram.noWrap size p hp
    exact c.fixed p (q.signature.holds p inFull)
      (fun h => q.signatureFrame p ⟨h,inFull⟩) (fun h => q.signatureFlag p ⟨h,inFull⟩)
  have alignSP : (s.reg 2#5).toNat % 8 = 0 := by
    have h := (c.stack.slice 1280 32 (by decide) (by decide) (by decide)).aligned
    rw [show 1280 = 1280 + 0 from rfl, slotSlice c.locals.1] at h
    simpa only [slot, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have even : base.toNat % 2 = 0 := by have := q.key.caller.aligned; omega
  obtain ⟨next, out, run, atPC, local', platform, result⟩ :=
    compare_run c.wrapper q.holdsWorkText
      (fun i hi => q.readCode _ (q.key.caller.wrapper _
        (caller_region_contains_offset (rootText base) c.wrapper.ram.noWrap i hi)))
      pc even c.locals (c.slotRead 0 32 (by decide) (by decide)) (inputArea ▸ input)
      alignSP (c.locals.2.2.2.1.symm ▸ q.signatureAligned) env (tick + ev.length) now board c.run.state
  exact ⟨next, out, c.advance run local' platform, atPC, by rw [result, sig]⟩

theorem comparison_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + 346#64) (pcR : r.pc = base + 346#64)
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR, WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + 408#64 ∧ outR.pc = base + 408#64 ∧
      outL.reg 6#5 = (if fieldAt l (l.reg 2#5) = signatureR s then 1#64 else 0#64) ∧
      outR.reg 6#5 = (if fieldAt r (r.reg 2#5) = signatureR t then 1#64 else 0#64) ∧ ev.length = 18 := by
  obtain ⟨nextL, outL, l, atL, valL⟩ := left.comparePoint pcL boardL
  obtain ⟨nextR, outR, r, atR, valR⟩ := right.comparePoint pcR boardR
  have eq := localEvents_eq .compare (pcL.trans pcR.symm)
    (by rw [left.locals.1, right.locals.1, same.decode.stack])
    (left.locals.2.2.2.1.trans (same.signature.trans right.locals.2.2.2.1.symm))
    (left.locals.2.2.2.2.trans (same.flag.trans right.locals.2.2.2.2.symm))
  change observePolyCode comparePrefix _ = observePolyCode comparePrefix _ at eq
  rw [← eq] at r
  exact ⟨_, nextL, nextR, outL, outR, l, r, atL, atR, valL, valR,
    by rw [List.length_append, observePolyCode_length]; change comparePrefix.length + 1 = 18; decide +kernel⟩

end Crypto.Ed25519.Verify.RISCV64
