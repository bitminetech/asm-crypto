import Proofs.Ed25519Verify.ARM64HashProgress
import Proofs.Ed25519Verify.ARM64ReducePair

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.ScalarReduce.ARM64 (Text poolRegion inputAt blockAt whole_event_count scopeAt localsRegion outputRegion)
open Crypto.Ed25519.ScalarReduce (reference)
open Crypto.Ed25519.FePow.ARM64 (fieldAt field_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_valid)

set_option maxRecDepth 14000 in
private theorem reduceLengths : ∀ t : Text, (t.program 0#64).code.length ≤ (t.region 0#64).bytes := by
  intro t
  cases t <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem ReduceImages.current {base scope root s off text} (h : ReduceImages base scope text root.mem)
    (c : RootCursor base scope root s off) (q : PreludeInput base scope root text) :
    ReduceImages base scope text s.mem := by
  let b := reduceBase base
  have keep (p : BitVec 64) (hit : text.Contains p) :=
    c.externalCells p (q.textOwned p hit) (fun stack => q.textApart p ⟨stack, hit⟩)
  refine ⟨?_, h.codeFit, h.codeInside, ⟨h.pool.1, ?_⟩, h.poolInside, ?_⟩
  · intro t
    apply codeLoaded_of_cells (h.code t)
    intro i hi
    have n : i < (t.region b).bytes := by
      cases t
      · exact Nat.lt_of_lt_of_le hi (reduceLengths .entry)
      · exact Nat.lt_of_lt_of_le hi (reduceLengths .multiply)
      · exact Nat.lt_of_lt_of_le hi (reduceLengths .addition)
    have addr : (t.program b).base = (t.region b).base := by cases t <;> rfl
    rw [addr]
    exact keep _ (h.codeInside t _ (caller_region_contains_offset _ (h.codeFit t) i n))
  · intro p hit
    rw [canRead_cells_eq s.mem root.mem p 1]
    · exact h.pool.2 p hit
    · intro i hi
      have iz : i = 0 := by omega
      simp only [iz, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact keep p (h.poolInside p hit)
  · intro i
    refine (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ ?_).trans (h.poolWords i)
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (h.poolInside _ (caller_region_contains_offset _ h.pool.1 _ (by change 8 * i.val + j.val < 136; omega)))

private theorem reduceArgs {base s entry} (h : ChildArgs .reduce base s entry) :
    entry.readReg64 .x0 = entry.sp + 384#64 ∧ entry.readReg64 .x1 = entry.sp + 448#64 ∧
      entry.readReg64 .lr = base + 176#64 :=
  ⟨(congrArg Prod.fst h.regs).trans (congrArg (· + 384#64) h.sp.symm),
    (congrArg (fun v => v.2.1) h.regs).trans (congrArg (· + 448#64) h.sp.symm), h.link⟩

private theorem blockField (s : State) (p : BitVec 64) : blockAt s.mem p = fieldAt s p := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  exact UInt8.toBitVec_inj.mp ((field_byte s p ⟨i, hi⟩).symm)

private theorem inputDigest (s : State) :
    inputAt s = digestAt s (s.readReg64 .x0) := by
  apply Vector.ext
  intro i hi
  unfold inputAt
  by_cases before : i < 32
  · rw [Vector.getElem_append_left before]
    simp only [blockAt, digestAt, Vector.getElem_ofFn]
  · have ge : 32 ≤ i := by omega
    rw [Vector.getElem_append_right hi ge]
    simp only [blockAt, digestAt, Vector.getElem_ofFn]
    have sum : (32 : BitVec 64) + BitVec.ofNat 64 (i - 32) = BitVec.ofNat 64 i := by
      change BitVec.ofNat 64 32 + BitVec.ofNat 64 (i - 32) = _
      rw [← BitVec.ofNat_add, show 32 + (i - 32) = i by omega]
    rw [BitVec.add_assoc, sum]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3800000 in
theorem StagePair.reduce {base text scopeL scopeR rootL rootR s t limit digestL digestR}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t 164 limit)
    (imgL : ReduceImages base scopeL text rootL.mem) (imgR : ReduceImages base scopeR text rootR.mem)
    (dataL : digestAt s (s.sp + 384#64) = digestL) (dataR : digestAt t (t.sp + 384#64) = digestR) :
    ∃ u v, Nonempty (StagePair ctx u v 176 (limit + 3 + 753)) ∧
      fieldAt u (u.sp + 448#64) = reference digestL ∧ fieldAt v (v.sp + 448#64) = reference digestR ∧
      (∀ n, n + 32 ≤ 128 →
        fieldAt u (u.sp + BitVec.ofNat 64 n) = fieldAt s (s.sp + BitVec.ofNat 64 n)) ∧
      (∀ n, n + 32 ≤ 128 →
        fieldAt v (v.sp + BitVec.ofNat 64 n) = fieldAt t (t.sp + BitVec.ofNat 64 n)) := by
  obtain ⟨a, b, ⟨d⟩, argsL, argsR, sameL, sameR⟩ := p.dispatch (stage := .reduce) (by intro h; cases h)
  obtain ⟨ai, ao, al⟩ := reduceArgs argsL
  obtain ⟨bi, bo, bl⟩ := reduceArgs argsR
  let l := reduceReady ctx.left d.cursorL (imgL.current d.cursorL ctx.left) ai ao al
  let r := reduceReady ctx.right d.cursorR (imgR.current d.cursorR ctx.right) bi bo bl
  have agree : Crypto.Ed25519.ScalarReduce.ARM64.SamePublic l.invocation.cpu r.invocation.cpu :=
    ⟨ai.trans ((congrArg (· + 384#64) d.sameSP).trans bi.symm),
      ao.trans ((congrArg (· + 448#64) d.sameSP).trans bo.symm), d.sameSP, al.trans bl.symm⟩
  obtain ⟨u, v, lp, rp, uc, vc, lu, rv, fl, fr⟩ :=
    l.pair r d.cursorL d.cursorR ctx.left ctx.right agree ctx.envL ctx.envR d.nextLeft d.nextRight ctx.fpcrL ctx.fpcrR
  have extract {scope : BorrowScope} {root before child out : State} {digest : Vector UInt8 64}
      (q : PreludeInput base scope root text) (c : RootCursor base scope root before 164)
      (entry : RootCursor base scope root child 736) (done : RootCursor base scope root out 176)
      (ready : ReduceReady base scope root child) (src : child.readReg64 .x0 = child.sp + 384#64)
      (dst : child.readReg64 .x1 = child.sp + 448#64) (same : SameCellsOn scope.protected before.mem child.mem)
      (data : digestAt before (before.sp + 384#64) = digest)
      (value : Crypto.Ed25519.ScalarReduce.ARM64.Result ready.invocation out) :
      fieldAt out (out.sp + 448#64) = reference digest := by
    have input : inputAt ready.invocation.cpu = digest := by
      rw [ready.cpu, inputDigest]
      rw [src, entry.sameStack c, ← data]
      apply Vector.ext
      intro i hi
      simp only [digestAt, Vector.getElem_ofFn]
      have valid : (slot before 384 64).Valid := rootSlice c.sp 384 64 ▸ (c.stack.slice 1600 64 (by decide)).1
      let addr := before.sp + 384#64 + BitVec.ofNat 64 i
      have hit : (slot before 384 64).Contains addr := caller_region_contains_offset _ valid i hi
      change UInt8.ofBitVec (child.mem.read8 addr) = UInt8.ofBitVec (before.mem.read8 addr)
      unfold Memory.read8
      rw [same addr (c.slotProtected (by decide) q.privateStack addr hit)]
    have output := value.bytes
    rw [blockField, input, ready.cpu] at output
    change fieldAt out (child.readReg64 .x1) = reference digest at output
    rwa [dst, entry.sameStack done] at output
  have saved {scope : BorrowScope} {root before child out : State}
      (q : PreludeInput base scope root text) (a : RootCursor base scope root before 164)
      (b : RootCursor base scope root child 736) (c : RootCursor base scope root out 176)
      (dst : child.readReg64 .x1 = child.sp + 448#64) (same : SameCellsOn scope.protected before.mem child.mem)
      (keep : ∀ p, scope.protected p → ¬(scopeAt (reduceBase base) child).exclusive p → out.mem.cells p = child.mem.cells p)
      (n : Nat) (fit : n + 32 ≤ 128) :
      fieldAt out (out.sp + BitVec.ofNat 64 n) = fieldAt before (before.sp + BitVec.ofNat 64 n) := by
    rw [c.sameStack a]
    apply field_eq_of_cells
    intro i
    let addr := before.sp + BitVec.ofNat 64 n + BitVec.ofNat 64 i.val
    have slotFit : 1216 + n + 32 ≤ 1920 := by omega
    have valid : (slot before n 32).Valid := rootSlice a.sp n 32 ▸ (a.stack.slice _ _ slotFit).1
    have h : (slot before n 32).Contains addr := caller_region_contains_offset _ valid i.val i.isLt
    have owned := a.slotProtected slotFit q.privateStack addr h
    have frame := stackRegion_valid root.sp 1920 a.stack.space
    have source : (regionSlice (localFrame root.sp) (1216 + n) 32).Contains addr := by
      rw [rootSlice a.sp n 32]
      exact h
    refine (keep addr owned ?_).trans (same addr owned).symm
    rintro (locals | output)
    · have eq : regionSlice (localFrame root.sp) 992 224 = localsRegion child :=
        childSlice b.sp (n := 224) (by decide)
      exact regionSlices_disjoint _ _ _ _ _ frame (by omega) (by change _ ≤ 1920; omega) addr ⟨eq ▸ locals, source⟩
    · have eq : regionSlice (localFrame root.sp) 1664 32 = outputRegion child := by
        rw [rootSlice b.sp 448 32, slot, outputRegion, dst]
      exact regionSlices_disjoint _ _ _ _ _ frame (by omega) (by change _ ≤ 1920; decide) addr ⟨source, eq ▸ output⟩
  exact ⟨u, v, ⟨d.append lp rp uc vc (Nat.le_of_eq (whole_event_count _))⟩,
    extract ctx.left p.cursorL d.cursorL uc l ai ao sameL dataL lu, extract ctx.right p.cursorR d.cursorR vc r bi bo sameR dataR rv,
    saved ctx.left p.cursorL d.cursorL uc ao sameL fl, saved ctx.right p.cursorR d.cursorR vc bo sameR fr⟩

end Crypto.Ed25519.Verify.ARM64
