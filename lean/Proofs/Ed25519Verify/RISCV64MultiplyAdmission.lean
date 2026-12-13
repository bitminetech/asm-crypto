import Proofs.Ed25519Verify.RISCV64MultiplyStage

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointMul.RISCV64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def Multiply.Slot.stage : Multiply.Slot → Stage
  | .basePoint => .baseMul
  | .publicKey => .keyMul

def Multiply.Slot.scalarAddress (root s : CPU) : Multiply.Slot → Addr
  | .basePoint => root.reg 12#5 + 32#64
  | .publicKey => s.reg 2#5 + 448#64

def Multiply.Slot.pointAddress (base : Addr) (s : CPU) : Multiply.Slot → Addr
  | .basePoint => (basePointArea base).base
  | .publicKey => s.reg 2#5

theorem Dispatch.multiplyABI {base root before after} {slot : Multiply.Slot}
    (d : Dispatch slot.stage base before after) (loc : Locals root before)
    (pc : before.pc = base + BitVec.ofNat 64 slot.stage.start) :
    Multiply.ABI slot base root after ∧
    after.reg 10#5 = slot.scalarAddress root after ∧ after.reg 11#5 = slot.pointAddress base after := by
  have keep : after.reg 2#5 = before.reg 2#5 := d.keep 2 (by decide)
  have x : after.reg 10#5 = (slot.stage.args before).1 := congrArg Prod.fst d.args
  have y : after.reg 11#5 = (slot.stage.args before).2.1 := congrArg (fun x => x.2.1) d.args
  have z : after.reg 12#5 = (slot.stage.args before).2.2 := congrArg (fun x => x.2.2) d.args
  cases slot
  <;> simp only [Multiply.Slot.stage, Stage.args] at x y z
  · refine ⟨⟨d.pc, (d.locals loc).1, ?_, d.returnAddress⟩, ?_, ?_⟩
    · rw [z, keep]; rfl
    · exact x.trans (congrArg (· + 32#64) loc.2.2.2.1)
    · rw [y, pc, BitVec.add_assoc]; rfl
  · refine ⟨⟨d.pc, (d.locals loc).1, ?_, d.returnAddress⟩, ?_, ?_⟩
    · rw [z, keep]; rfl
    · rw [x, Multiply.Slot.scalarAddress, keep]; rfl
    · rw [y, Multiply.Slot.pointAddress, keep]; rfl

theorem WorkCursor.slotRead {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (off n : Nat) (fit : 1280 + off + n ≤ 2000) (pos : 0 < n) :
    ReadArea (workScope root scope) s (Crypto.Ed25519.Verify.RISCV64.slot s off n) := by
  rw [← slotSlice c.locals.1]
  refine ⟨c.stack.ram.offset fit pos, ?_, ?_⟩
  · intro p hp
    exact q.holdsWork p (regionSlice_inside _ _ _ c.stack.ram.noWrap fit p hp)
  · intro p hp
    exact c.stack.readable p (regionSlice_inside _ _ _ c.stack.ram.noWrap fit p hp)

theorem WorkCursor.readSlice {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    {r : Region} (read : ReadArea scope root r) (stack : (rootFrame root).Disjoint r)
    (flag : (flagArea root).Disjoint r)
    (off n : Nat) (fit : off + n ≤ r.bytes) (pos : 0 < n) :
    ReadArea (workScope root scope) s (regionSlice r off n) := by
  let old := c.read read stack flag
  exact ⟨old.ram.offset fit pos,
    fun p h => old.holds p (regionSlice_inside _ _ _ old.ram.noWrap fit p h),
    fun p h => old.read p (regionSlice_inside _ _ _ old.ram.noWrap fit p h)⟩

theorem WorkCursor.multiplyInput {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} {kind : Multiply.Slot} (c : WorkCursor q env tick m begin ev now s)
    (x : s.reg 10#5 = kind.scalarAddress root s) (y : s.reg 11#5 = kind.pointAddress base s)
    (valid : PointEncode.WellFormed (PointAdd.RISCV64.pointAt s (inputRegion s).base)) :
    Multiply.Input kind base root s (workScope root scope) := by
  have split {r : Region} (inside : ∀ p, r.Contains p → text.Contains p) :
      (rootFrame root).Disjoint r ∧ (flagArea root).Disjoint r :=
    ⟨fun p h => q.key.caller.codeApart _ ⟨h.1, inside _ h.2⟩,
      fun p h => q.key.flagText _ ⟨h.1, inside _ h.2⟩⟩
  have generator := split q.linked.generatorInside
  have scalp : ReadArea (workScope root scope) s (scalarRegion s) := by
    unfold scalarRegion
    rw [x]
    cases kind
    · exact c.readSlice q.signature q.signatureFrame q.signatureFlag 32 32 (by change _ ≤ 64; decide) (by decide)
    · exact c.slotRead 448 32 (by decide) (by decide)
  have pointp : ReadArea (workScope root scope) s (inputRegion s) := by
    unfold inputRegion
    rw [y]
    cases kind
    · exact c.read q.linked.generator generator.1 generator.2
    · simpa [Multiply.Slot.pointAddress, slot, BitVec.add_zero] using
        c.slotRead 0 128 (by decide) (by decide)
  have inputAlign : (inputRegion s).base.toNat % 8 = 0 := by
    change (s.reg 11#5).toNat % 8 = 0
    rw [y]
    cases kind
    · exact Crypto.Poly1305.RISCV64.aligned_add _ _ q.key.caller.aligned (by decide)
    · have h := c.stack.slice 1280 128 (by decide) (by decide) (by decide)
      have addr := congrArg Region.base (slotSlice c.locals.1 0 128)
      rw [show (1280 + 0 : Nat) = 1280 from rfl] at addr
      rw [addr] at h
      simpa [Multiply.Slot.pointAddress, slot] using h.aligned
  refine ⟨q.key.caller.aligned, c.stack, c.multiplyText, scalp, pointp, inputAlign, valid,
    fun p h => q.holdsText _ (q.linked.multiplyInside _ (.inl h)),
    fun p h => q.holdsText _ (q.linked.multiplyInside _ (.inr h)), fun _ => Or.inl, ?_, ?_⟩
  all_goals
    intro p h shared
    have rootMem : (rootFrame root).Contains p := by
      apply regionSlice_inside _ _ _ c.stack.ram.noWrap _ p h
      change _ ≤ 2000
      cases kind <;> decide
    rcases shared with code | coeff | scalar | point
    · exact q.key.caller.codeApart _ ⟨rootMem, q.linked.multiplyInside _ (.inl code)⟩
    · exact q.key.caller.codeApart _ ⟨rootMem, q.linked.multiplyInside _ (.inr coeff)⟩
    · unfold scalarRegion at scalar
      rw [x] at scalar
      cases kind
      · apply q.signatureFrame p
        refine ⟨rootMem, ?_⟩
        exact regionSlice_inside _ 32 32 q.signature.ram.noWrap (by change _ ≤ 64; decide) p scalar
      · have sa : (⟨s.reg 2#5 + 448#64, 32⟩ : Region) = regionSlice (rootFrame root) 1728 32 :=
          (slotSlice c.locals.1 448 32).symm
        rw [Multiply.Slot.scalarAddress, sa] at scalar
        first
        | exact regionSlices_disjoint _ 32 1248 1728 32 c.stack.ram.noWrap (by decide) (by change _ ≤ 2000; decide) p ⟨h, scalar⟩
        | exact regionSlices_disjoint _ 1536 128 1728 32 c.stack.ram.noWrap (by decide) (by change _ ≤ 2000; decide) p ⟨h, scalar⟩
    · unfold inputRegion at point
      rw [y] at point
      cases kind
      · exact generator.1 p ⟨rootMem, point⟩
      · have pa : (⟨s.reg 2#5, 128⟩ : Region) = regionSlice (rootFrame root) 1280 128 := by
          simpa only [slot, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (slotSlice c.locals.1 0 128).symm
        rw [Multiply.Slot.pointAddress, pa] at point
        first
        | exact regionSlices_disjoint _ 32 1248 1280 128 c.stack.ram.noWrap (by decide) (by change _ ≤ 2000; decide) p ⟨h, point⟩
        | exact regionSlices_disjoint _ 1280 128 1536 128 c.stack.ram.noWrap (by decide) (by change _ ≤ 2000; decide) p ⟨point, h⟩


theorem multiply_dispatch_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre} (kind : Multiply.Slot)
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (same : SamePublic a b)
    (pcL : l.pc = base + BitVec.ofNat 64 kind.stage.start)
    (pcR : r.pc = base + BitVec.ofNat 64 kind.stage.start)
    (validL : PointEncode.WellFormed (PointAdd.RISCV64.pointAt l (kind.pointAddress base l)))
    (validR : PointEncode.WellFormed (PointAdd.RISCV64.pointAt r (kind.pointAddress base r)))
    (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR j k, ∃ (callL callR : Call (Multiply.mulBase base)),
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      callL.cpu = j ∧ callR.cpu = k ∧
      j.reg 10#5 = kind.scalarAddress s l ∧ k.reg 10#5 = kind.scalarAddress t r ∧
      j.reg 11#5 = kind.pointAddress base l ∧ k.reg 11#5 = kind.pointAddress base r ∧
      j.reg 12#5 = l.reg 2#5 + BitVec.ofNat 64 kind.output ∧
      k.reg 12#5 = r.reg 2#5 + BitVec.ofNat 64 kind.output ∧
      (∀ p, (workScope s scopeL).protected p → j.mem.cells p = l.mem.cells p) ∧
      (∀ p, (workScope t scopeR).protected p → k.mem.cells p = r.mem.cells p) ∧
      ReferenceResult callL outL ∧ ReferenceResult callR outR ∧
      outL.pc = base + BitVec.ofNat 64 kind.link ∧ outR.pc = base + BitVec.ofNat 64 kind.link ∧
      ev.length ≤ 7 + instructionBound ∧
      (∀ p, (workScope s scopeL).protected p →
        ¬(regionSlice (rootFrame s) 32 1248).Contains p →
        ¬(regionSlice (rootFrame s) (1280 + kind.output) 128).Contains p →
        outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, (workScope t scopeR).protected p →
        ¬(regionSlice (rootFrame t) 32 1248).Contains p →
        ¬(regionSlice (rootFrame t) (1280 + kind.output) 128).Contains p →
        outR.mem.cells p = r.mem.cells p) := by
  obtain ⟨front, next1, next2, j, k, lj, rk, dl, dr, jl, kr, bound⟩ :=
    dispatch_pair left right kind.stage pcL pcR boardL boardR
  obtain ⟨al, sl, pl⟩ := dl.multiplyABI left.locals pcL
  obtain ⟨ar, sr, pr⟩ := dr.multiplyABI right.locals pcR
  have sp : l.reg 2#5 = r.reg 2#5 := by rw [left.locals.1, right.locals.1, same.decode.stack]
  have jL : j.reg 2#5 = l.reg 2#5 := dl.keep 2 (by decide)
  have kR : k.reg 2#5 = r.reg 2#5 := dr.keep 2 (by decide)
  have pointL : j.reg 11#5 = kind.pointAddress base l := by
    rw [pl]
    cases kind
    · rfl
    · exact jL
  have pointR : k.reg 11#5 = kind.pointAddress base r := by
    rw [pr]
    cases kind
    · rfl
    · exact kR
  have scalarL : j.reg 10#5 = kind.scalarAddress s l := by
    rw [sl]
    cases kind
    · rfl
    · exact congrArg (· + 448#64) jL
  have scalarR : k.reg 10#5 = kind.scalarAddress t r := by
    rw [sr]
    cases kind
    · rfl
    · exact congrArg (· + 448#64) kR
  have pointEq : j.reg 11#5 = k.reg 11#5 := by
    rw [pointL, pointR]
    cases kind
    · rfl
    · exact sp
  have scalarEq : j.reg 10#5 = k.reg 10#5 := by
    rw [scalarL, scalarR]
    cases kind
    · exact congrArg (· + 32#64) same.signature
    · exact congrArg (· + 448#64) sp
  have loadedL : PointAdd.RISCV64.pointAt j (inputRegion j).base =
      PointAdd.RISCV64.pointAt l (kind.pointAddress base l) := by
    unfold PointAdd.RISCV64.pointAt
    rw [show (inputRegion j).base = kind.pointAddress base l from pointL]
    apply congrArg
    funext i
    apply congrArg UInt8.ofBitVec
    apply read8_of_cell
    apply jl
    have reg : ReadArea (workScope s scopeL) l ⟨kind.pointAddress base l,128⟩ := by
      cases kind
      · exact left.read a.linked.generator
          (fun p h => a.key.caller.codeApart p ⟨h.1, a.linked.generatorInside p h.2⟩)
          (fun p h => a.key.flagText p ⟨h.1, a.linked.generatorInside p h.2⟩)
      · simpa [Multiply.Slot.pointAddress, slot] using left.slotRead 0 128 (by decide) (by decide)
    exact reg.holds _ (caller_region_contains_offset _ reg.ram.noWrap i.val i.isLt)
  have loadedR : PointAdd.RISCV64.pointAt k (inputRegion k).base =
      PointAdd.RISCV64.pointAt r (kind.pointAddress base r) := by
    unfold PointAdd.RISCV64.pointAt
    rw [show (inputRegion k).base = kind.pointAddress base r from pointR]
    apply congrArg
    funext i
    apply congrArg UInt8.ofBitVec
    apply read8_of_cell
    apply kr
    have reg : ReadArea (workScope t scopeR) r ⟨kind.pointAddress base r,128⟩ := by
      cases kind
      · exact right.read b.linked.generator
          (fun p h => b.key.caller.codeApart p ⟨h.1, b.linked.generatorInside p h.2⟩)
          (fun p h => b.key.flagText p ⟨h.1, b.linked.generatorInside p h.2⟩)
      · simpa [Multiply.Slot.pointAddress, slot] using right.slotRead 0 128 (by decide) (by decide)
    exact reg.holds _ (caller_region_contains_offset _ reg.ram.noWrap i.val i.isLt)
  let il := lj.multiplyInput sl pl (loadedL.symm ▸ validL)
  let ir := rk.multiplyInput sr pr (loadedR.symm ▸ validR)
  obtain ⟨tail, nextL, nextR, outL, outR, cl, cr, valueL, valueR, endL, endR, count, cellsL, cellsR⟩ :=
    multiply_stage_pair lj rk al ar il ir same.decode.stack scalarEq pointEq
      (boardL.of_system (fun reg hh => (lj.run.system reg hh).trans (left.run.system reg hh).symm))
      (boardR.of_system (fun reg hh => (rk.run.system reg hh).trans (right.run.system reg hh).symm))
  rw [List.append_assoc] at cl cr
  refine ⟨front ++ tail, nextL, nextR, outL, outR, j, k, _, _, cl, cr, rfl, rfl,
    scalarL, scalarR, pointL, pointR, al.output.trans (congrArg (· + _) jL),
    ar.output.trans (congrArg (· + _) kR), jl, kr, valueL, valueR, endL, endR, ?_, ?_, ?_⟩
  · rw [List.length_append]; omega
  · intro p h noScratch noDest
    exact (cellsL p h (fun w => noScratch ((Multiply.geometry al).1 ▸ w))
      (fun w => noDest ((Multiply.geometry al).2 ▸ w))).trans (jl p h)
  · intro p h noScratch noDest
    exact (cellsR p h (fun w => noScratch ((Multiply.geometry ar).1 ▸ w))
      (fun w => noDest ((Multiply.geometry ar).2 ▸ w))).trans (kr p h)


theorem WorkCursor.basePoint {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s) :
    PointAdd.RISCV64.pointAt s (basePointArea base).base = Crypto.Ed25519.PublicKey.basePointBytes := by
  apply Vector.ext
  intro i hi
  rw [PointAdd.RISCV64.pointAt, Vector.getElem_ofFn]
  have area := caller_region_contains_offset _ q.linked.generator.ram.noWrap i hi
  have same := c.fixed _ (q.linked.generator.holds _ area)
    (fun h => q.key.caller.codeApart _ ⟨h,q.linked.generatorInside _ area⟩)
    (fun h => q.key.flagText _ ⟨h,q.linked.generatorInside _ area⟩)
  rw [read8_of_cell _ same, q.linked.generatorBytes ⟨i, hi⟩, UInt8.ofBitVec_toBitVec]

end Crypto.Ed25519.Verify.RISCV64
