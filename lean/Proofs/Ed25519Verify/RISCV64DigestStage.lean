import Proofs.Ed25519Verify.RISCV64GateComposition

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt field_eq_cells)
open Crypto.Ed25519.Hash.RISCV64 (fullFrame digestRegion)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt)
open Crypto.Ed25519.ScalarReduce.RISCV64 (inputAt stackRegion outputRegion scopeAt instructionCount)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

set_option maxRecDepth 16000
set_option maxHeartbeats 500000

def verifyDigest (root : CPU) (bytes : ByteArray) := (Crypto.Reference.Ed25519HashRFC.reference (hashPrefix root) bytes).2

theorem slot_contains {root : CPU} (ram : RAMWindow (rootFrame root).base 2000) {off n p}
    (fit : off + n ≤ 2000) (hp : (regionSlice (rootFrame root) off n).Contains p) : (rootFrame root).Contains p :=
  regionSlice_inside _ _ _ ram.noWrap fit p hp

theorem slot_excludes {root : CPU} (ram : RAMWindow (rootFrame root).base 2000) {lo ln hi hn p}
    (sep : lo + ln ≤ hi) (fit : hi + hn ≤ 2000)
    (one : (regionSlice (rootFrame root) lo ln).Contains p)
    (two : (regionSlice (rootFrame root) hi hn).Contains p) : False :=
  regionSlices_disjoint _ _ _ _ _ ram.noWrap sep fit p ⟨one, two⟩

theorem slotField_eq {root a b : CPU} (off : Nat)
    (aSP : a.reg 2#5 = root.reg 2#5 - 720#64) (bSP : b.reg 2#5 = root.reg 2#5 - 720#64)
    (ram : RAMWindow (rootFrame root).base 2000) (fits : 1280 + off + 32 ≤ 2000)
    (each : ∀ p, (regionSlice (rootFrame root) (1280 + off) 32).Contains p →
      a.mem.cells p = b.mem.cells p) :
    fieldAt a (a.reg 2#5 + BitVec.ofNat 64 off) = fieldAt b (b.reg 2#5 + BitVec.ofNat 64 off) := by
  rw [bSP, ← aSP]
  apply field_eq_cells
  intro i
  apply each
  rw [slotSlice aSP]
  exact caller_region_contains_offset _ (by
    rw [← slotSlice aSP]
    exact (ram.offset fits (by decide)).noWrap) i.val i.isLt

theorem Digest_input {s : CPU} {digest : Vector UInt8 64}
    (each : ∀ i : Fin 64, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = digest[i.val].toBitVec) :
    inputAt s = digest := by
  apply Vector.ext
  intro i hi
  by_cases low : i < 32
  · rw [inputAt, Vector.getElem_append_left low]
    simp only [blockAt, Vector.getElem_ofFn, Crypto.Ed25519.ScalarReduce.RISCV64.inputRegion]
    exact (congrArg UInt8.ofBitVec (each ⟨i, hi⟩)).trans (UInt8.ofBitVec_toBitVec _)
  · rw [inputAt, Vector.getElem_append_right hi (by omega)]
    have addr : s.reg 10#5 + 32#64 + BitVec.ofNat 64 (i - 32) = s.reg 10#5 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add,
        show 32 + (i - 32) = i by omega]
    simp only [blockAt, Vector.getElem_ofFn, Crypto.Ed25519.ScalarReduce.RISCV64.inputRegion]
    exact (congrArg (fun p => UInt8.ofBitVec (s.mem.read8 p)) addr).trans
      ((congrArg UInt8.ofBitVec (each ⟨i, hi⟩)).trans (UInt8.ofBitVec_toBitVec _))

theorem blockAsField (s : CPU) (addr : Addr) : blockAt s.mem addr = fieldAt s addr := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn]
  exact (field_byte s addr ⟨i,hi⟩).symm

private theorem prefixTransport {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now a b}
    (after : WorkCursor q env tick m begin ev now a) (oldSP : b.reg 2#5 = root.reg 2#5 - 720#64)
    (orig : PrefixCopied root b) (cells : ∀ p, (workScope root scope).protected p → a.mem.cells p = b.mem.cells p) :
    PrefixCopied root a := by
  exact ⟨(slotField_eq 480 after.locals.1 oldSP after.stack.ram (by decide)
      (fun p h => cells _ (q.holdsWork _ (slot_contains after.stack.ram (by decide) h)))).trans orig.r,
    (slotField_eq 512 after.locals.1 oldSP after.stack.ram (by decide)
      (fun p h => cells _ (q.holdsWork _ (slot_contains after.stack.ram (by decide) h)))).trans orig.key⟩

theorem digest_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + 152#64) (pcR : r.pc = base + 152#64)
    (tableL : l.reg 28#5 = base + 0x1728#64) (tableR : r.reg 28#5 = base + 0x1728#64)
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + 230#64 ∧ outR.pc = base + 230#64 ∧
      fieldAt outL (outL.reg 2#5 + 448#64) = ScalarReduce.reference (verifyDigest s a.message.bytes) ∧
      fieldAt outR (outR.reg 2#5 + 448#64) = ScalarReduce.reference (verifyDigest t b.message.bytes) ∧
      pointAt outL (outL.reg 2#5) = pointAt l (l.reg 2#5) ∧ pointAt outR (outR.reg 2#5) = pointAt r (r.reg 2#5) ∧
      ev.length ≤ 20000 * a.message.bytes.size + 1400000 := by
  obtain ⟨copy, _, _, p, q, cpL, cpR, pp, qp, tabL, tabR, prefixL, prefixR, copyCount, cpl, cpr⟩ :=
    copy_hash_prefix_pair left right pcL pcR same boardL boardR
  obtain ⟨dispatchH, _, _, h, k, dhL, dhR, callH_L, callH_R, frameH_L, frameH_R, dispatchCount⟩ :=
    dispatch_pair cpL cpR .hash pp qp
      (boardL.of_system (fun i hi => (cpL.run.system i hi).trans (left.run.system i hi).symm))
      (boardR.of_system (fun i hi => (cpR.run.system i hi).trans (right.run.system i hi).symm))
  have ahL := callH_L.hashABI cpL.locals (tabL.trans tableL)
  have ahR := callH_R.hashABI cpR.locals (tabR.trans tableR)
  have prefixL' := prefixTransport dhL cpL.locals.1 prefixL frameH_L
  have prefixR' := prefixTransport dhR cpR.locals.1 prefixR frameH_R
  obtain ⟨hash, _, _, u, v, hL, hR, hu, hv, digestL, digestR, hashCount, khL, khR⟩ :=
    hash_stage_pair dhL dhR ahL ahR same (hashPrefix s) (hashPrefix t) (hashPrefix_width _) (hashPrefix_width _)
      (prefixL'.at_register ahL.prefixPtr) (prefixR'.at_register ahR.prefixPtr)
      (boardL.of_system (fun i hi => (dhL.run.system i hi).trans (left.run.system i hi).symm))
      (boardR.of_system (fun i hi => (dhR.run.system i hi).trans (right.run.system i hi).symm))
  obtain ⟨dispatchR, _, _, f, g, drL, drR, callR_L, callR_R, frameR_L, frameR_R, dispatchCountR⟩ :=
    dispatch_pair hL hR .reduce hu hv
      (boardL.of_system (fun i hi => (hL.run.system i hi).trans (left.run.system i hi).symm))
      (boardR.of_system (fun i hi => (hR.run.system i hi).trans (right.run.system i hi).symm))
  have arL := callR_L.reduceABI hL.locals
  have arR := callR_R.reduceABI hR.locals
  have input {root room text} {ins : EntryInput base room root text}
      {h u f : CPU} (ah : Hash.ABI base root h) (ar : Reduce.ABI base root f)
      (ram : RAMWindow (rootFrame root).base 2000)
      (read : ∀ i : Fin 64, u.mem.read8 (h.reg 2#5 + 384#64 + BitVec.ofNat 64 i.val) =
        (verifyDigest root ins.message.bytes)[i.val].toBitVec)
      (keep : ∀ p, (workScope root room).protected p → f.mem.cells p = u.mem.cells p) :
      inputAt f = verifyDigest root ins.message.bytes := by
    apply Digest_input
    intro i
    have addr : f.reg 10#5 = h.reg 2#5 + 384#64 := by rw [ar.input, ar.stack, ah.sp]
    rw [addr, read8_of_cell _ (keep _ ?_)]
    · exact read i
    · apply ins.holdsWork
      apply slot_contains ram (by decide : 1664 + 64 ≤ 2000)
      rw [slotSlice ah.sp 384 64]
      exact caller_region_contains_offset _ (by
        rw [← slotSlice ah.sp 384 64]; exact (ram.offset (by decide : 1664 + 64 ≤ 2000) (by decide)).noWrap)
        i.val i.isLt
  have inputL := input ahL arL left.stack.ram digestL frameR_L
  have inputR := input ahR arR right.stack.ram digestR frameR_R
  obtain ⟨reduce, nextL, nextR, outL, outR, invL, invR, finiL, finiR, cpuL, cpuR, vL, vR, oL, oR, reduceCount, krL, krR⟩ :=
    reduce_stage_pair drL drR arL arR same
      (boardL.of_system (fun i hi => (drL.run.system i hi).trans (left.run.system i hi).symm))
      (boardR.of_system (fun i hi => (drR.run.system i hi).trans (right.run.system i hi).symm))
  have value {root f out : CPU} {inv : Crypto.Ed25519.ScalarReduce.RISCV64.Invocation (Reduce.reduceBase base)}
      (v : Crypto.Ed25519.ScalarReduce.RISCV64.Result inv out) (cpu : inv.cpu = f) (ar : Reduce.ABI base root f)
      {dg : Vector UInt8 64} (h : inputAt f = dg) :
      fieldAt out (out.reg 2#5 + 448#64) = ScalarReduce.reference dg := by
    have same := v.bytes
    rw [cpu, h] at same
    change blockAt out.mem (f.reg 11#5) = _ at same
    rw [ar.output, ← show out.reg 2#5 = f.reg 2#5 from v.stack.trans (congrArg (fun u : CPU => u.reg 2#5) cpu),
      blockAsField] at same
    exact same
  have preserved {root ambient text} {ins : EntryInput base ambient root text} {l p h u f out : CPU}
      (first : Locals root l) (last : Locals root out) (ah : Hash.ABI base root h)
      (ar : Reduce.ABI base root f) (ram : RAMWindow (rootFrame root).base 2000)
      (copy : ∀ p', (workScope root ambient).protected p' →
        ¬(regionSlice (rootFrame root) 1760 32).Contains p' →
        ¬(regionSlice (rootFrame root) 1792 32).Contains p' → p.mem.cells p' = l.mem.cells p')
      (enterH : ∀ p', (workScope root ambient).protected p' → h.mem.cells p' = p.mem.cells p')
      (hash : ∀ p', (workScope root ambient).protected p' → ¬(fullFrame h).Contains p' →
        ¬(digestRegion h).Contains p' → u.mem.cells p' = h.mem.cells p')
      (enterR : ∀ p', (workScope root ambient).protected p' → f.mem.cells p' = u.mem.cells p')
      (reduce : ∀ p', (workScope root ambient).protected p' →
        ¬(scopeAt (Reduce.reduceBase base) f).exclusive p' → out.mem.cells p' = f.mem.cells p') :
      pointAt out (out.reg 2#5) = pointAt l (l.reg 2#5) := by
    have geoH := Hash.geometry ah ins.extent
    have geoR := Reduce.geometry ar
    have mem (p' : Addr) (hit : (regionSlice (rootFrame root) 1280 128).Contains p') :
        out.mem.cells p' = l.mem.cells p' := by
      have held := ins.holdsWork _ (slot_contains ram (by decide) hit)
      have reduceAway : ¬(scopeAt (Reduce.reduceBase base) f).exclusive p' := fun w =>
        w.elim (fun hk => slot_excludes ram (by decide) (by decide) (geoR.1 ▸ hk) hit)
          (fun hk => slot_excludes ram (by decide) (by decide) hit (geoR.2.2 ▸ hk))
      exact (reduce _ held reduceAway).trans ((enterR _ held).trans ((hash _ held
        (fun w => slot_excludes ram (by decide) (by decide) (geoH.1 ▸ w) hit)
        (fun w => slot_excludes ram (by decide) (by decide) hit (geoH.2.2.2.2 ▸ w))).trans
        ((enterH _ held).trans (copy _ held
          (fun w => slot_excludes ram (by decide) (by decide) hit w)
          (fun w => slot_excludes ram (by decide) (by decide) hit w)))))
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      slotPoint_eq 0 last.1 first.1 ram (by decide) (fun p' h => read8_of_cell _ (mem p' h))
  simp only [List.append_assoc] at finiL finiR
  refine ⟨copy ++ dispatchH ++ hash ++ dispatchR ++ reduce, nextL, nextR, outL, outR, ?_, ?_, oL, oR,
    value vL cpuL arL inputL, value vR cpuR arR inputR,
    preserved (ins := a) left.locals finiL.locals ahL arL left.stack.ram cpl frameH_L khL frameR_L krL,
    preserved (ins := b) right.locals finiR.locals ahR arR right.stack.ram cpr frameH_R khR frameR_R krR, ?_⟩
  · simpa only [List.append_assoc] using finiL
  · simpa only [List.append_assoc] using finiR
  have reducerBound : instructionCount ≤ 34000 := by decide +kernel
  simp only [List.length_append]
  omega

end Crypto.Ed25519.Verify.RISCV64
