import Proofs.Ed25519Verify.RISCV64PrivateSlots
import Proofs.Ed25519Verify.RISCV64Products

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open EthLib.Base.ByteOrder (toLE)

set_option maxHeartbeats 1000000

def Subtract.Slot.copyBlock : Subtract.Slot → CopyBlock
  | .x => .x
  | .t => .t

def Subtract.Slot.resume : Subtract.Slot → Nat
  | .x => 302
  | .t => 328

theorem WorkCursor.copyNegated {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (k : Subtract.Slot) (pc : s.pc = base + BitVec.ofNat 64 k.link) (board : ScalarBoard now) :
    ∃ next out, WorkCursor q env tick m begin (ev ++ observePolyCode k.copyBlock.code s) next out ∧
      out.pc = base + BitVec.ofNat 64 k.resume ∧
      fieldAt out (out.reg 2#5 + BitVec.ofNat 64 k.argument) = fieldAt s (s.reg 2#5) ∧
      (∀ p, (workScope root scope).protected p →
        ¬(regionSlice (rootFrame root) (1280 + k.argument) 32).Contains p → out.mem.cells p = s.mem.cells p) ∧
      (observePolyCode k.copyBlock.code s).length = 8 := by
  have src : (⟨k.copyBlock.copy.from s, 32⟩ : Region) = slot s 0 32 := by cases k <;> rfl
  have dst : (⟨k.copyBlock.copy.to s, 32⟩ : Region) = slot s k.argument 32 := by cases k <;> rfl
  have sSlot : slot s 0 32 = regionSlice (rootFrame root) 1280 32 := (slotSlice c.locals.1 0 32).symm
  have dSlot := (slotSlice c.locals.1 k.argument 32).symm
  have size : 1280 + k.argument + 32 ≤ 1888 := by cases k <;> decide
  have fit : 1280 + k.argument + 32 ≤ 2000 := by omega
  have offset : (1280 + k.argument) % 8 = 0 := by cases k <;> decide
  have apart : (⟨k.copyBlock.copy.to s, 32⟩ : Region).Disjoint ⟨k.copyBlock.copy.from s, 32⟩ := by
    rw [src, dst, sSlot, dSlot]
    intro p h
    exact slot_excludes c.stack.ram (by cases k <;> decide) fit h.2 h.1
  have srcAlign : (k.copyBlock.copy.from s).toNat % 8 = 0 := by
    change ((⟨k.copyBlock.copy.from s,32⟩ : Region).base).toNat % 8 = 0
    rw [src,sSlot]
    exact (c.stack.slice 1280 32 (by decide) (by decide) (by decide)).aligned
  have dstAlign : (k.copyBlock.copy.to s).toNat % 8 = 0 := by
    change ((⟨k.copyBlock.copy.to s,32⟩ : Region).base).toNat % 8 = 0
    rw [dst,dSlot]
    exact (c.stack.slice _ 32 fit (by decide) offset).aligned
  have started : s.pc = base + BitVec.ofNat 64 k.copyBlock.start := by cases k <;> exact pc
  obtain ⟨next, out, run, atPC, _, val, frame, count⟩ := c.copy k.copyBlock started board
    (src.symm ▸ c.slotRead 0 32 (by decide) (by decide))
    (dst.symm ▸ c.slotWrite k.argument 32 size (by decide)) srcAlign dstAlign apart
  have sp := run.locals.1.trans c.locals.1.symm
  refine ⟨next, out, run, ?_, ?_, ?_, count⟩
  · rw [atPC, pc, BitVec.add_assoc]
    cases k <;> rfl
  · rw [sp]
    cases k <;> simpa only [Copy32.from, Copy32.to, Subtract.Slot.copyBlock, CopyBlock.copy, copyX, copyT,
      Subtract.Slot.argument, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using val
  · intro p h away
    apply frame p h
    rwa [dst,dSlot]

theorem copy_negated_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre} (k : Subtract.Slot)
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + BitVec.ofNat 64 k.link) (pcR : r.pc = base + BitVec.ofNat 64 k.link)
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + BitVec.ofNat 64 k.resume ∧ outR.pc = base + BitVec.ofNat 64 k.resume ∧
      fieldAt outL (outL.reg 2#5 + BitVec.ofNat 64 k.argument) = fieldAt l (l.reg 2#5) ∧
      fieldAt outR (outR.reg 2#5 + BitVec.ofNat 64 k.argument) = fieldAt r (r.reg 2#5) ∧
      (∀ p, (workScope s scopeL).protected p → ¬(regionSlice (rootFrame s) (1280 + k.argument) 32).Contains p →
        outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, (workScope t scopeR).protected p → ¬(regionSlice (rootFrame t) (1280 + k.argument) 32).Contains p →
        outR.mem.cells p = r.mem.cells p) ∧ ev.length = 8 := by
  obtain ⟨nextL, outL, l, pcLo, valL, frameL, count⟩ := left.copyNegated k pcL boardL
  obtain ⟨nextR, outR, r, pcRo, valR, frameR, _⟩ := right.copyNegated k pcR boardR
  have eq := copy_trace k.copyBlock (pcL.trans pcR.symm)
    (by rw [left.locals.1, right.locals.1, same.decode.stack])
    (left.locals.2.1.trans (same.decode.key.trans right.locals.2.1.symm))
    (left.locals.2.2.2.1.trans (same.signature.trans right.locals.2.2.2.1.symm))
  rw [← eq] at r
  exact ⟨_, nextL, nextR, outL, outR, l, r, pcLo, pcRo, valL, valR, frameL, frameR, count⟩

open Crypto.Ed25519.PointEncode (coordinate)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.ARM64.Imported (read8_of_cell)

def SlotFrame (root : CPU) (scope : BorrowScope) (start done : CPU) (off : Nat) : Prop :=
  ∀ p, (workScope root scope).protected p → ¬(regionSlice (rootFrame root) off 32).Contains p →
    done.mem.cells p = start.mem.cells p

theorem SlotFrame.keep {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s t off} (f : SlotFrame root scope s t off)
    (c : WorkCursor q env tick m begin ev now s) (sp : Locals root t)
    (k : Nat) (fits : 1280 + k + 32 ≤ 2000) (wfit : off + 32 ≤ 2000)
    (apart : off + 32 ≤ 1280 + k ∨ 1280 + k + 32 ≤ off) :
    fieldAt t (t.reg 2#5 + BitVec.ofNat 64 k) = fieldAt s (s.reg 2#5 + BitVec.ofNat 64 k) := by
  apply slotField_eq k sp.1 c.locals.1 c.stack.ram fits
  intro p hp
  apply f p (q.holdsWork _ (slot_contains c.stack.ram fits hp))
  intro hw
  exact apart.elim (fun h => slot_excludes c.stack.ram h fits hw hp)
    (fun h => slot_excludes c.stack.ram h wfit hp hw)

theorem SlotFrame.keepPoint {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s t off} (f : SlotFrame root scope s t off)
    (c : WorkCursor q env tick m begin ev now s) (sp : Locals root t)
    (k : Nat) (fits : 1280 + k + 128 ≤ 2000) (wfit : off + 32 ≤ 2000)
    (apart : off + 32 ≤ 1280 + k ∨ 1280 + k + 128 ≤ off) :
    pointAt t (t.reg 2#5 + BitVec.ofNat 64 k) = pointAt s (s.reg 2#5 + BitVec.ofNat 64 k) := by
  apply slotPoint_eq k sp.1 c.locals.1 c.stack.ram fits
  intro p hp
  apply read8_of_cell
  apply f p (q.holdsWork _ (slot_contains c.stack.ram fits hp))
  intro hw
  exact apart.elim (fun h => slot_excludes c.stack.ram h fits hw hp)
    (fun h => slot_excludes c.stack.ram h wfit hp hw)

structure Negated (start done : CPU) : Prop where
  base : baseProduct done = baseProduct start
  x : coordinate (keyProduct done) 0 = Sub.reference (toLE 32 0) (coordinate (keyProduct start) 0)
  y : coordinate (keyProduct done) 1 = coordinate (keyProduct start) 1
  z : coordinate (keyProduct done) 2 = coordinate (keyProduct start) 2
  t : coordinate (keyProduct done) 3 = Sub.reference (toLE 32 0) (coordinate (keyProduct start) 3)

theorem Negated.of_steps {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin pre ez ex ec et ed now nz nx nc nt nd s z x c t d}
    (a : WorkCursor q env tick m begin pre now s)
    (j : WorkCursor q env tick m begin ez nz z)
    (b : WorkCursor q env tick m begin ex nx x)
    (k : WorkCursor q env tick m begin ec nc c)
    (l : WorkCursor q env tick m begin et nt t)
    (r : WorkCursor q env tick m begin ed nd d)
    (jF : SlotFrame root scope s z 1856)
    (bF : SlotFrame root scope z x 1280)
    (kF : SlotFrame root scope x c 1536)
    (lF : SlotFrame root scope c t 1280)
    (rF : SlotFrame root scope t d 1632)
    (zero : fieldAt z (z.reg 2#5 + 576#64) = toLE 32 0)
    (xSub : fieldAt x (x.reg 2#5) = Sub.reference (fieldAt z (z.reg 2#5 + 576#64))
      (fieldAt z (z.reg 2#5 + 256#64)))
    (xCopy : fieldAt c (c.reg 2#5 + 256#64) = fieldAt x (x.reg 2#5))
    (tSub : fieldAt t (t.reg 2#5) = Sub.reference (fieldAt c (c.reg 2#5 + 576#64))
      (fieldAt c (c.reg 2#5 + 352#64)))
    (tCopy : fieldAt d (d.reg 2#5 + 352#64) = fieldAt t (t.reg 2#5)) : Negated s d := by
  have track {off : Nat} (fit : 1280 + off + 32 ≤ 2000)
      (a₁ : 1856 + 32 ≤ 1280 + off ∨ 1280 + off + 32 ≤ 1856)
      (a₂ : 1280 + 32 ≤ 1280 + off ∨ 1280 + off + 32 ≤ 1280)
      (a₃ : 1536 + 32 ≤ 1280 + off ∨ 1280 + off + 32 ≤ 1536)
      (a₄ : 1632 + 32 ≤ 1280 + off ∨ 1280 + off + 32 ≤ 1632) :
      fieldAt d (d.reg 2#5 + BitVec.ofNat 64 off) = fieldAt s (s.reg 2#5 + BitVec.ofNat 64 off) :=
    (rF.keep l r.locals off fit (by decide) a₄).trans
      ((lF.keep k l.locals off fit (by decide) a₂).trans
      ((kF.keep b k.locals off fit (by decide) a₃).trans
      ((bF.keep j b.locals off fit (by decide) a₂).trans (jF.keep a j.locals off fit (by decide) a₁))))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (rF.keepPoint l r.locals 128 (by decide) (by decide) (by decide)).trans
      ((lF.keepPoint k l.locals 128 (by decide) (by decide) (by decide)).trans
      ((kF.keepPoint b k.locals 128 (by decide) (by decide) (by decide)).trans
      ((bF.keepPoint j b.locals 128 (by decide) (by decide) (by decide)).trans
        (jF.keepPoint a j.locals 128 (by decide) (by decide) (by decide)))))
  · unfold keyProduct
    rw [pointCoordinate, pointCoordinate]
    change fieldAt d (d.reg 2#5 + 256#64 + 0#64) =
      Sub.reference (toLE 32 0) (fieldAt s (s.reg 2#5 + 256#64 + 0#64))
    simp only [BitVec.add_zero]
    exact (rF.keep l r.locals 256 (by decide) (by decide) (by decide)).trans
      ((lF.keep k l.locals 256 (by decide) (by decide) (by decide)).trans
      (xCopy.trans (xSub.trans (congrArg₂ Sub.reference zero
        (jF.keep a j.locals 256 (by decide) (by decide) (by decide))))))
  · unfold keyProduct
    rw [pointCoordinate, pointCoordinate, BitVec.add_assoc, BitVec.add_assoc]
    exact track (off := 288) (by decide) (by decide) (by decide) (by decide) (by decide)
  · unfold keyProduct
    rw [pointCoordinate, pointCoordinate, BitVec.add_assoc, BitVec.add_assoc]
    exact track (off := 320) (by decide) (by decide) (by decide) (by decide) (by decide)
  · unfold keyProduct
    rw [pointCoordinate, pointCoordinate, BitVec.add_assoc, BitVec.add_assoc]
    refine tCopy.trans (tSub.trans (congrArg₂ Sub.reference ?_ ?_))
    · exact (kF.keep b k.locals 576 (by decide) (by decide) (by decide)).trans
        ((bF.keep j b.locals 576 (by decide) (by decide) (by decide)).trans zero)
    · exact (kF.keep b k.locals 352 (by decide) (by decide) (by decide)).trans
        ((bF.keep j b.locals 352 (by decide) (by decide) (by decide)).trans
        (jF.keep a j.locals 352 (by decide) (by decide) (by decide)))

theorem negation_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + 258#64) (pcR : r.pc = base + 258#64)
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR, WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + 328#64 ∧ outR.pc = base + 328#64 ∧
      Negated l outL ∧ Negated r outR ∧ ev.length ≤ 145 := by
  obtain ⟨e, _, _, _, _, jl, jr, jlpc, jrpc, jlv, jrv, jlf, jrf, ne⟩ :=
    zero_slot_pair left right pcL pcR same boardL boardR
  obtain ⟨f, _, _, _, _, xl, xr, xlpc, xrpc, xlv, xrv, xlf, xrf, nf⟩ :=
    subtract_stage_pair .x jl jr jlpc jrpc same
      (boardL.of_system (fun reg h => (jl.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (jr.run.system reg h).trans (right.run.system reg h).symm))
  obtain ⟨g, _, _, _, _, cl, cr, clpc, crpc, clv, crv, clf, crf, ng⟩ :=
    copy_negated_pair .x xl xr xlpc xrpc same
      (boardL.of_system (fun reg h => (xl.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (xr.run.system reg h).trans (right.run.system reg h).symm))
  obtain ⟨h, _, _, _, _, tl, tr, tlpc, trpc, tlv, trv, tlf, trf, nh⟩ :=
    subtract_stage_pair .t cl cr clpc crpc same
      (boardL.of_system (fun reg h => (cl.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (cr.run.system reg h).trans (right.run.system reg h).symm))
  obtain ⟨i, finalL, finalR, _, _, dl, dr, dlpc, drpc, dlv, drv, dlf, drf, ni⟩ :=
    copy_negated_pair .t tl tr tlpc trpc same
      (boardL.of_system (fun reg h => (tl.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (tr.run.system reg h).trans (right.run.system reg h).symm))
  refine ⟨e ++ f ++ g ++ h ++ i, finalL, finalR, _, _, ?_, ?_, dlpc, drpc,
    Negated.of_steps left jl xl cl tl dl jlf xlf clf tlf dlf jlv xlv clv tlv dlv,
    Negated.of_steps right jr xr cr tr dr jrf xrf crf trf drf jrv xrv crv trv drv, ?_⟩
  · simpa only [List.append_assoc] using dl
  · simpa only [List.append_assoc] using dr
  · simp only [List.length_append]
    omega

end Crypto.Ed25519.Verify.RISCV64
