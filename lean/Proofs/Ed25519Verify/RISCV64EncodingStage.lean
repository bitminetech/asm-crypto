import Proofs.Ed25519Verify.RISCV64AdditionStage

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointEncode.RISCV64 (pointAt outputRegion exponentRegion)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (EncoderText)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canRead_cells_eq)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

theorem Dispatch.encodeABI {base root s u} (d : Dispatch .encode base s u) (loc : Locals root s) :
    Encode.ABI base root u := by
  have sp := d.keep 2 (by decide)
  exact ⟨d.pc, (d.locals loc).1, (congrArg Prod.fst d.args).trans (congrArg (· + 384#64) sp.symm),
    (congrArg (fun p => p.2.1) d.args).trans sp.symm, d.returnAddress⟩

def WorkCursor.encoderText {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s) :
    EncoderText (Encode.encodeBase base) s := by
  let old := q.linked.encode
  have inside p (h : (exponentRegion (Encode.encodeBase base)).Contains p) :=
    q.linked.encodeInside p (.inr (.inr (.inr (.inr h))))
  have same p (h : (exponentRegion (Encode.encodeBase base)).Contains p) :=
    c.fixed p (q.key.caller.holds p (inside p h))
      (fun x => q.key.caller.codeApart p ⟨x,inside p h⟩)
      (fun x => q.key.flagText p ⟨x,inside p h⟩)
  have mulBase : PointEncode.RISCV64.multiplyBase (Encode.encodeBase base) =
      PointEncode.RISCV64.powerBase (Encode.encodeBase base) + 400#64 := by
    simp only [PointEncode.RISCV64.multiplyBase, PointEncode.RISCV64.powerBase, BitVec.add_assoc]
    rfl
  refine ⟨c.code old.text (fun p h => q.linked.encodeInside p (.inl h)),
    c.code old.power (fun p h => q.linked.encodeInside p (.inr (.inl h))),
    c.code old.multiply (fun p h => q.linked.encodeInside p (.inr (.inr (.inl (by
      rw [mulBase] at h
      exact h))))),
    c.code old.freeze (fun p h => q.linked.encodeInside p (.inr (.inr (.inr (.inl h))))),
    old.exponent, old.exponentAligned, ?_, ?_⟩
  · intro p hp
    rw [canRead_cells_eq _ _ _ _ (fun i hi => by
      have z : i = 0 := by omega
      simpa only [z, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same p hp)]
    exact old.exponentRead p hp
  · refine (FePow.RISCV64.field_eq_cells s root (exponentRegion (Encode.encodeBase base)).base ?_).trans old.literal
    intro i
    exact same _ (caller_region_contains_offset _ old.exponent.noWrap i.val i.isLt)

theorem WorkCursor.encodeLayout {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s) :
    Encode.Layout base root (workScope root scope) := by
  refine ⟨c.stack.ram, c.stack.enough, c.stack.aligned, q.key.caller.aligned, ?_,
    fun p h => q.key.caller.holds p (q.linked.encodeInside p h), ?_⟩
  · intro off n p fit h
    left
    have valid : (workArea root).Valid := by
      change ((rootFrame root).base + 0#64).toNat + 1888 ≤ 2^64
      simpa only [BitVec.add_zero] using
        (c.stack.ram.offset (by decide : 0 + 1888 ≤ 2000) (by decide)).noWrap
    apply regionSlice_inside (workArea root) off n valid fit p
    simpa only [workArea, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  · exact fun p h => q.readCode p (q.linked.encodeInside p h)

theorem dispatched_sum {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s out} (c : WorkCursor q env tick m begin ev now s)
    (d : Dispatch .encode base s out)
    (same : ∀ p, (workScope root scope).protected p → out.mem.cells p = s.mem.cells p) :
    pointAt out = sumPoint s := by
  have abi := d.encodeABI c.locals
  have fit : 1280 + 384 + 128 ≤ 2000 := by decide
  have eq := slotPoint_eq 384 abi.stack c.locals.1 c.stack.ram fit (fun p h =>
    read8_of_cell p (same p (q.holdsWork _ (slot_contains c.stack.ram fit h))))
  have a : pointAt out = PointAdd.RISCV64.pointAt out (out.reg 10#5) := rfl
  rw [a, abi.point]
  exact eq

theorem encoding_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + 338#64) (pcR : r.pc = base + 338#64)
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR)
    (goodL : WellFormed (sumPoint l)) (goodR : WellFormed (sumPoint r)) :
    ∃ ev nextL nextR outL outR, WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + 346#64 ∧ outR.pc = base + 346#64 ∧
      fieldAt outL (outL.reg 2#5) = (PointEncode.reference (sumPoint l)).2 ∧
      fieldAt outR (outR.reg 2#5) = (PointEncode.reference (sumPoint r)).2 ∧
      ev.length ≤ 7 + PointEncode.RISCV64.instructionBound := by
  obtain ⟨f, mL, mR, u, v, j, k, dl, dr, cellsL, cellsR, nF⟩ :=
    dispatch_pair left right .encode pcL pcR boardL boardR
  have abiL := dl.encodeABI left.locals
  have abiR := dr.encodeABI right.locals
  have inL := dispatched_sum left dl cellsL
  have inR := dispatched_sum right dr cellsR
  let cl := Encode.admit j.encodeLayout abiL j.encoderText (inL.symm ▸ goodL)
    (by simpa only [regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using j.stack.slice 0 2000 (by decide) (by decide) (by decide))
  let cr := Encode.admit k.encodeLayout abiR k.encoderText (inR.symm ▸ goodR)
    (by simpa only [regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using k.stack.slice 0 2000 (by decide) (by decide) (by decide))
  have sp : u.reg 2#5 = v.reg 2#5 := by rw [abiL.stack, abiR.stack, same.decode.stack]
  have agree : PointEncode.RISCV64.SamePublic cl.toInvocation cr.toInvocation :=
    ⟨sp, by change u.reg 10#5 = v.reg 10#5; rw [abiL.point, abiR.point, sp],
      abiL.output.trans (sp.trans abiR.output.symm), abiL.link.trans abiR.link.symm⟩
  have insideL := Encode.contained j.encodeLayout abiL
  have insideR := Encode.contained k.encodeLayout abiR
  obtain ⟨x, y, nextL, nextR, g, nG, stepL, stepR, stateL, stateR, sysL, sysR, valL, valR, rightsL, rightsR⟩ :=
    Encode.paired cl cr agree insideL insideR envL envR
      (tickL + (pre ++ f).length) (tickR + (pre ++ f).length) mL mR
      (boardL.of_system (fun reg h => (j.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (k.run.system reg h).trans (right.run.system reg h).symm))
      j.run.state k.run.state
  have keep {base root u x} {call : PointEncode.RISCV64.Call (Encode.encodeBase base)}
      (entry : call.cpu = u) (loc : Locals root u) (res : PointEncode.RISCV64.ReferenceResult call x) :
      Locals root x := by
    have save := res.saved
    rw [entry] at save
    exact ⟨res.stack.trans (congrArg (fun z : CPU => z.reg 2#5) entry |>.trans loc.1),
      (save ⟨1,by decide⟩).trans loc.2.1, (save ⟨2,by decide⟩).trans loc.2.2.1,
      (save ⟨3,by decide⟩).trans loc.2.2.2.1, (save ⟨4,by decide⟩).trans loc.2.2.2.2⟩
  have result {base root u x} {call : PointEncode.RISCV64.Call (Encode.encodeBase base)}
      (entry : call.cpu = u) (abi : Encode.ABI base root u)
      (res : PointEncode.RISCV64.ReferenceResult call x) :
      fieldAt x (x.reg 2#5) = (PointEncode.reference (pointAt u)).2 := by
    rw [res.stack, entry]
    have value := res.bytes
    rw [entry] at value
    simpa only [outputRegion, abi.output] using value
  have pathL : Progress (workScope s scopeL) envL (tickL + (pre ++ f).length) mL u g nextL x :=
    ⟨stepL, stateL, sysL, fun e h a ha => insideL.access (rightsL e h a ha)⟩
  have pathR : Progress (workScope t scopeR) envR (tickR + (pre ++ f).length) mR v g nextR y :=
    ⟨stepR, stateR, sysR, fun e h a ha => insideR.access (rightsR e h a ha)⟩
  exact ⟨f ++ g, nextL, nextR, x, y,
    by simpa only [List.append_assoc] using j.advance pathL (keep (rfl : cl.cpu = u) j.locals valL) valL.platform,
    by simpa only [List.append_assoc] using k.advance pathR (keep (rfl : cr.cpu = v) k.locals valR) valR.platform,
    valL.pc.trans abiL.link, valR.pc.trans abiR.link,
    (result (rfl : cl.cpu = u) abiL valL).trans (congrArg (fun p => (PointEncode.reference p).2) inL),
    (result (rfl : cr.cpu = v) abiR valR).trans (congrArg (fun p => (PointEncode.reference p).2) inR),
    by simp only [List.length_append]; omega⟩

end Crypto.Ed25519.Verify.RISCV64
