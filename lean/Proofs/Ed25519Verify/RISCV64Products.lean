import Proofs.Ed25519Verify.RISCV64DigestStage

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt field_eq_cells)
open Crypto.Ed25519.PublicKey (basePointBytes basePointBytes_formed)
open Crypto.Ed25519.PointMul.RISCV64 (scalarAt scalarRegion inputRegion outputRegion ReferenceResult Call instructionBound)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

def signatureS (s : CPU) := fieldAt s (s.reg 12#5 + 32#64)
def baseProduct (s : CPU) := pointAt s (s.reg 2#5 + 128#64)
def keyProduct (s : CPU) := pointAt s (s.reg 2#5 + 256#64)

structure ProductValues (root start out : CPU) (bytes : ByteArray) where
  formed : PointEncode.WellFormed (pointAt start (start.reg 2#5))
  base : PointMul.Result (signatureS root) basePointBytes (baseProduct out) basePointBytes_formed
  key : PointMul.Result (ScalarReduce.reference (verifyDigest root bytes))
    (pointAt start (start.reg 2#5)) (keyProduct out) formed

private theorem scalar_eq_field (s : CPU) (p : Addr) : scalarAt s p = fieldAt s p := by
  apply Vector.ext
  intro i hi
  simp only [scalarAt, Vector.getElem_ofFn]
  exact (field_byte s p ⟨i,hi⟩).symm

private theorem multiply_value {base : Addr} {call : Call base} {out : CPU}
    {scalar : PointEncode.Encoding} {point product : PointEncode.PointBytes}
    (r : ReferenceResult call out)
    (sc : fieldAt call.cpu (scalarRegion call.cpu).base = scalar)
    (pt : pointAt call.cpu (inputRegion call.cpu).base = point)
    (pr : pointAt out (outputRegion call.cpu).base = product)
    (valid : PointEncode.WellFormed point) : PointMul.Result scalar point product valid := by
  have value := r.value
  rw [scalar_eq_field, sc, pr] at value
  simpa only [pt] using value

private theorem original_scalar {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    {j : CPU} (reg : j.reg 10#5 = root.reg 12#5 + 32#64)
    (cells : ∀ p, (workScope root scope).protected p → j.mem.cells p = s.mem.cells p) :
    fieldAt j (j.reg 10#5) = signatureS root := by
  rw [reg]
  have orig := c.keepsField q.signature q.signatureFrame q.signatureFlag 32 (by change _ ≤ 64; decide)
  refine Eq.trans ?_ orig
  apply Crypto.Ed25519.FePow.RISCV64.field_eq_cells
  intro i
  apply cells
  have h := (c.read q.signature q.signatureFrame q.signatureFlag).holds
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (caller_region_contains_offset (signatureArea root) q.signature.ram.noWrap _ (by
    change 32 + i.val < 64
    have := i.isLt; omega))

private theorem entered_generator {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    {j : CPU} (reg : j.reg 11#5 = (basePointArea base).base)
    (cells : ∀ p, (workScope root scope).protected p → j.mem.cells p = s.mem.cells p) :
    pointAt j (j.reg 11#5) = basePointBytes := by
  rw [reg, ← c.basePoint]
  apply Vector.ext
  intro i hi
  simp only [pointAt, Vector.getElem_ofFn]
  apply congrArg UInt8.ofBitVec
  apply read8_of_cell
  apply cells
  exact .inl (q.linked.generator.holds _ (caller_region_contains_offset _ q.linked.generator.ram.noWrap _ hi))

private theorem base_value {base : Addr} {root scope text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    {j out : CPU} {call : Call (Multiply.mulBase base)} (cpu : call.cpu = j)
    (scalar : j.reg 10#5 = root.reg 12#5 + 32#64)
    (point : j.reg 11#5 = (basePointArea base).base)
    (dest : j.reg 12#5 = s.reg 2#5 + 128#64)
    (outSP : out.reg 2#5 = root.reg 2#5 - 720#64)
    (same : ∀ p, (workScope root scope).protected p → j.mem.cells p = s.mem.cells p)
    (result : ReferenceResult call out) :
    PointMul.Result (signatureS root) basePointBytes (baseProduct out) basePointBytes_formed := by
  apply multiply_value result _ _ _ basePointBytes_formed
  · rw [cpu]
    exact original_scalar c scalar same
  · rw [cpu]
    exact entered_generator c point same
  · unfold outputRegion baseProduct
    rw [cpu]
    change pointAt out (j.reg 12#5) = _
    rw [dest, c.locals.1, outSP]

private theorem preserves_near {base scope root text} {q : EntryInput base scope root text}
    {l out : CPU} (ram : RAMWindow (rootFrame root).base 2000)
    {kind : Multiply.Slot} (off len : Nat)
    (fit : 1280 + off + len ≤ 2000)
    (disjoint : (regionSlice (rootFrame root) (1280 + off) len).Disjoint
      (regionSlice (rootFrame root) (1280 + kind.output) 128))
    (cells : ∀ p, (workScope root scope).protected p → ¬(regionSlice (rootFrame root) 32 1248).Contains p →
      ¬(regionSlice (rootFrame root) (1280 + kind.output) 128).Contains p → out.mem.cells p = l.mem.cells p) :
    ∀ p, (regionSlice (rootFrame root) (1280 + off) len).Contains p → out.mem.cells p = l.mem.cells p := by
  intro p hp
  apply cells p (q.holdsWork _ (slot_contains ram fit hp))
  · intro scratch
    exact slot_excludes ram (by omega : 32 + 1248 ≤ 1280 + off) fit scratch hp
  · exact fun dst => disjoint p ⟨hp,dst⟩

theorem products_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + 230#64) (pcR : r.pc = base + 230#64)
    (smallL : fieldAt l (l.reg 2#5 + 448#64) = ScalarReduce.reference (verifyDigest s a.message.bytes))
    (smallR : fieldAt r (r.reg 2#5 + 448#64) = ScalarReduce.reference (verifyDigest t b.message.bytes))
    (goodL : PointEncode.WellFormed (pointAt l (l.reg 2#5)))
    (goodR : PointEncode.WellFormed (pointAt r (r.reg 2#5)))
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + 258#64 ∧ outR.pc = base + 258#64 ∧
      Nonempty (ProductValues s l outL a.message.bytes) ∧ Nonempty (ProductValues t r outR b.message.bytes) ∧
      ev.length ≤ 2 * (7 + instructionBound) := by
  obtain ⟨front, _, _, p, q, j, k, cL, cR, leftP, rightP, cpuL, cpuR, ssL, ssR, ptL, ptR,
    outAtL, outAtR, cellsL, cellsR, resL, resR, pcP, pcQ, frontCount, memoL, memoR⟩ :=
    multiply_dispatch_pair .basePoint left right same pcL pcR
      (left.basePoint.symm ▸ basePointBytes_formed) (right.basePoint.symm ▸ basePointBytes_formed) boardL boardR
  have bpL := base_value left cpuL ssL ptL outAtL leftP.locals.1 cellsL resL
  have bpR := base_value right cpuR ssR ptR outAtR rightP.locals.1 cellsR resR
  have pq {root ambient text} {ins : EntryInput base ambient root text} {start finish : CPU}
      (lo : Locals root start) (hi : Locals root finish) (ram : RAMWindow (rootFrame root).base 2000)
      (frame : ∀ p, (workScope root ambient).protected p → ¬(regionSlice (rootFrame root) 32 1248).Contains p →
        ¬(regionSlice (rootFrame root) 1408 128).Contains p → finish.mem.cells p = start.mem.cells p) :
      pointAt finish (finish.reg 2#5) = pointAt start (start.reg 2#5) := by
    have protected' := preserves_near (q := ins) (kind := .basePoint) ram 0 128 (by decide)
      (fun p h => slot_excludes ram (by decide) (by decide) h.1 h.2) frame
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      slotPoint_eq 0 hi.1 lo.1 ram (by decide) (fun p hp => read8_of_cell _ (protected' p hp))
  have decodedL := pq (ins := a) left.locals leftP.locals left.stack.ram memoL
  have decodedR := pq (ins := b) right.locals rightP.locals right.stack.ram memoR
  obtain ⟨tail, nextL, nextR, outL, outR, j, k, cL, cR, finiL, finiR, cpuL, cpuR, ssL, ssR, ptL, ptR,
    destL, destR, cellsL, cellsR, resL, resR, oL, oR, tailCount, memoTailL, memoTailR⟩ :=
    multiply_dispatch_pair .publicKey leftP rightP same pcP pcQ (decodedL.symm ▸ goodL) (decodedR.symm ▸ goodR)
      (boardL.of_system (fun i hi => (leftP.run.system i hi).trans (left.run.system i hi).symm))
      (boardR.of_system (fun i hi => (rightP.run.system i hi).trans (right.run.system i hi).symm))
  have oneSide {root ambient text} {ins : EntryInput base ambient root text}
      {start mid entered out : CPU} {call : Call (Multiply.mulBase base)}
      (beg : Locals root start) (loc : Locals root mid) (finish : Locals root out)
      (ram : RAMWindow (rootFrame root).base 2000)
      (good : PointEncode.WellFormed (pointAt start (start.reg 2#5)))
      (old : fieldAt start (start.reg 2#5 + 448#64) = ScalarReduce.reference (verifyDigest root ins.message.bytes))
      (bp : PointMul.Result (signatureS root) basePointBytes (baseProduct mid) basePointBytes_formed)
      (decoded : pointAt mid (mid.reg 2#5) = pointAt start (start.reg 2#5))
      (front : ∀ p, (workScope root ambient).protected p → ¬(regionSlice (rootFrame root) 32 1248).Contains p →
        ¬(regionSlice (rootFrame root) 1408 128).Contains p → mid.mem.cells p = start.mem.cells p)
      (cpu : call.cpu = entered) (x : entered.reg 10#5 = mid.reg 2#5 + 448#64)
      (y : entered.reg 11#5 = mid.reg 2#5) (z : entered.reg 12#5 = mid.reg 2#5 + 256#64)
      (dispatch : ∀ p, (workScope root ambient).protected p → entered.mem.cells p = mid.mem.cells p)
      (res : ReferenceResult call out)
      (back : ∀ p, (workScope root ambient).protected p → ¬(regionSlice (rootFrame root) 32 1248).Contains p →
        ¬(regionSlice (rootFrame root) 1536 128).Contains p → out.mem.cells p = mid.mem.cells p) :
      ProductValues root start out ins.message.bytes := by
    refine ⟨good, ?_, ?_⟩
    · have fixed := preserves_near (q := ins) (kind := .publicKey) ram 128 128 (by decide)
          (fun p h => slot_excludes ram (by decide) (by decide) h.1 h.2) back
      have eq : baseProduct out = baseProduct mid :=
        slotPoint_eq 128 finish.1 loc.1 ram (by decide) (fun p hp => read8_of_cell _ (fixed p hp))
      exact eq.symm ▸ bp
    · apply multiply_value res _ _ _ good
      · rw [cpu]
        change fieldAt entered (entered.reg 10#5) = _
        rw [x]
        have fixed := preserves_near (q := ins) (kind := .basePoint) ram 448 32 (by decide)
          (fun p h => slot_excludes ram (by decide) (by decide) h.2 h.1) front
        have xval := slotField_eq 448 loc.1 beg.1 ram (by decide) fixed
        refine Eq.trans ?_ (xval.trans old)
        apply field_eq_cells
        intro i
        apply dispatch
        apply ins.holdsWork
        apply slot_contains ram (by decide : 1728+32 ≤ 2000)
        rw [slotSlice loc.1 448 32]
        exact caller_region_contains_offset _ (by
          rw [← slotSlice loc.1 448 32]; exact (ram.offset (by decide : 1728+32 ≤ 2000) (by decide)).noWrap)
          i.val i.isLt
      · rw [cpu]
        change pointAt entered (entered.reg 11#5) = _
        rw [y, ← decoded]
        apply Vector.ext
        intro i hi
        simp only [pointAt, Vector.getElem_ofFn]
        apply congrArg UInt8.ofBitVec
        apply read8_of_cell
        apply dispatch
        apply ins.holdsWork
        apply slot_contains ram (by decide : 1280+128 ≤ 2000)
        rw [slotSlice loc.1 0 128]
        have fits : (slot mid 0 128).Valid := by
          rw [← slotSlice loc.1 0 128]
          exact (ram.offset (by decide : 1280+128 ≤ 2000) (by decide)).noWrap
        simpa only [slot, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          caller_region_contains_offset (slot mid 0 128) fits i hi
      · rw [cpu]
        change pointAt out (entered.reg 12#5) = _
        unfold keyProduct
        rw [z, loc.1, finish.1]
  rw [List.append_assoc] at finiL finiR
  exact ⟨front ++ tail, nextL, nextR, outL, outR, finiL, finiR, oL, oR,
    ⟨oneSide left.locals leftP.locals finiL.locals left.stack.ram goodL smallL bpL decodedL memoL cpuL ssL ptL destL cellsL resL memoTailL⟩,
    ⟨oneSide right.locals rightP.locals finiR.locals right.stack.ram goodR smallR bpR decodedR memoR cpuR ssR ptR destR cellsR resR memoTailR⟩,
    by rw [List.length_append]; omega⟩

end Crypto.Ed25519.Verify.RISCV64
