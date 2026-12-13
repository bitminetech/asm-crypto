import Proofs.Ed25519Verify.RISCV64NegationStage

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Ed25519.PointAdd.RISCV64 (instructionRegion childRegion childBase coefficientRegion
  coefficientBytes childInstructions fieldOffset pointAt input rightInput output inputRegion rightRegion
  outputRegion borrow)
open Crypto.Ed25519.PointEncode (WellFormed fields)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def sumPoint (s : CPU) := pointAt s (s.reg 2#5 + 384#64)

theorem Dispatch.addABI {base root s u} (d : Dispatch .add base s u) (loc : Locals root s) :
    Addition.ABI base root u := by
  have sp := d.keep 2 (by decide)
  exact ⟨d.pc, (d.locals loc).1,
    (congrArg Prod.fst d.args).trans (congrArg (· + 128#64) sp.symm),
    (congrArg (fun p => p.2.1) d.args).trans (congrArg (· + 256#64) sp.symm),
    (congrArg (fun p => p.2.2) d.args).trans (congrArg (· + 384#64) sp.symm), d.returnAddress⟩

def WorkCursor.addInput {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (goodL : WellFormed (input s)) (goodR : WellFormed (rightInput s)) :
    Addition.Input base root s (workScope root scope) := by
  let ins := q.linked
  have within p (h : (coefficientRegion (Addition.addBase base)).Contains p) := ins.addInside p (.inr (.inr h))
  have apartL : (rootFrame root).Disjoint (coefficientRegion (Addition.addBase base)) :=
    fun p h => q.key.caller.codeApart p ⟨h.1, within p h.2⟩
  have apartR : (flagArea root).Disjoint (coefficientRegion (Addition.addBase base)) :=
    fun p h => q.key.flagText p ⟨h.1, within p h.2⟩
  refine ⟨q.key.caller.aligned, c.stack, c.code ins.add (fun p h => ins.addInside p (.inl h)),
    fun op => c.code (ins.addChild op) (fun p h => ins.addInside p (.inr (.inl ⟨op, by cases op <;> exact h⟩))),
    c.read ins.coefficient apartL apartR, ?_, fun p h => q.holdsText p (ins.addInside p h),
    fun p hp h => q.key.caller.codeApart p ⟨hp, ins.addInside p h⟩, goodL, goodR, fun _ => Or.inl⟩
  intro i
  let p := (coefficientRegion (Addition.addBase base)).base + BitVec.ofNat 64 i.val
  have atP : (coefficientRegion (Addition.addBase base)).Contains p :=
    caller_region_contains_offset _ ins.coefficient.ram.noWrap i.val i.isLt
  have same := c.fixed p (ins.coefficient.holds p atP) (fun h => apartL p ⟨h, atP⟩)
    (fun h => apartR p ⟨h, atP⟩)
  exact (congrArg UInt8.ofBitVec (read8_of_cell p same)).trans (ins.coefficientBytes i)

private theorem outside_region {base : Addr} {off len : Nat}
    (different : len ≤ (338#64 - BitVec.ofNat 64 off).toNat) :
    ¬(⟨base + BitVec.ofNat 64 off, len⟩ : Region).Contains (base + 338#64) := by
  intro h
  have eq : (base + 338#64) - (base + BitVec.ofNat 64 off) = 338#64 - BitVec.ofNat 64 off := by
    bv_omega
  have lo : (base + BitVec.ofNat 64 off).toNat ≤ (base + 338#64).toNat := h.1
  rw [← eq, BitVec.toNat_sub_of_le lo] at different
  have hi := h.2
  change (base + 338#64).toNat < (base + BitVec.ofNat 64 off).toNat + len at hi
  omega

private theorem WorkCursor.addLinkOutside {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (abi : Addition.ABI base root s) :
    ¬(borrow (Addition.addBase base) s).protected (s.reg 1#5) := by
  rw [abi.link]
  have linkText := q.key.caller.wrapper _ (caller_region_contains_offset (rootText base)
    c.wrapper.ram.noWrap 338 (by change 338 < extent; decide))
  have away : ¬(rootFrame root).Contains (base + 338#64) :=
    fun h => q.key.caller.codeApart _ ⟨h,linkText⟩
  obtain ⟨stack, lhs, rhs, out⟩ := Addition.geometry abi
  rintro ((h | ⟨op,h⟩ | h | h | h) | (h | h))
  · exact outside_region (off := 0xac0) (len := 502) (by decide) h
  · cases op
    all_goals
      simp only [childRegion, childBase, Addition.addBase, BitVec.add_assoc] at h
      exact outside_region (by decide) h
  · exact away (slot_contains c.stack.ram (by decide : 1408 + 128 ≤ 2000) (lhs ▸ h))
  · exact away (slot_contains c.stack.ram (by decide : 1536 + 128 ≤ 2000) (rhs ▸ h))
  · simp only [coefficientRegion, Addition.addBase, BitVec.add_assoc] at h
    exact outside_region (by decide) h
  · exact away (slot_contains c.stack.ram (by decide : 528 + 752 ≤ 2000) (stack ▸ h))
  · exact away (slot_contains c.stack.ram (by decide : 1664 + 128 ≤ 2000) (out ▸ h))

structure SumValue (start done : CPU) : Prop where
  valid : WellFormed (sumPoint done)
  value : (fields (sumPoint done)).point =
    PublicKey.add (fields (baseProduct start)).point (fields (keyProduct start)).point

theorem dispatched_points {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s out} (c : WorkCursor q env tick m begin ev now s)
    (d : Dispatch .add base s out)
    (same : ∀ p, (workScope root scope).protected p → out.mem.cells p = s.mem.cells p) :
    input out = baseProduct s ∧ rightInput out = keyProduct s := by
  have abi := d.addABI c.locals
  have eq (off : Nat) (fit : 1280 + off + 128 ≤ 2000) :=
    slotPoint_eq off abi.sp c.locals.1 c.stack.ram fit (fun p h =>
      read8_of_cell p (same p (q.holdsWork _ (slot_contains c.stack.ram fit h))))
  exact ⟨by rw [input, inputRegion]; change pointAt out (out.reg 10#5) = _; rw [abi.lhs]; exact eq 128 (by decide),
    by rw [rightInput, rightRegion]; change pointAt out (out.reg 11#5) = _; rw [abi.rhs]; exact eq 256 (by decide)⟩

theorem addition_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + 328#64) (pcR : r.pc = base + 328#64)
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR)
    (goodL : WellFormed (baseProduct l)) (goodR : WellFormed (baseProduct r))
    (negL : WellFormed (keyProduct l)) (negR : WellFormed (keyProduct r)) :
    ∃ ev nextL nextR outL outR, WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + 338#64 ∧ outR.pc = base + 338#64 ∧
      SumValue l outL ∧ SumValue r outR ∧ ev.length ≤ 2805 := by
  obtain ⟨f, mL, mR, u, v, j, k, dl, dr, cellsL, cellsR, nF⟩ :=
    dispatch_pair left right .add pcL pcR boardL boardR
  have abiL := dl.addABI left.locals
  have abiR := dr.addABI right.locals
  obtain ⟨inL, negInL⟩ := dispatched_points left dl cellsL
  obtain ⟨inR, negInR⟩ := dispatched_points right dr cellsR
  let il := j.addInput (inL.symm ▸ goodL) (negInL.symm ▸ negL)
  let ir := k.addInput (inR.symm ▸ goodR) (negInR.symm ▸ negR)
  let cl := Addition.admit abiL il
  let cr := Addition.admit abiR ir
  have sp : u.reg 2#5 = v.reg 2#5 := by rw [abiL.sp, abiR.sp, same.decode.stack]
  have paired : Crypto.Ed25519.PointAdd.RISCV64.SamePublic cl cr :=
    ⟨sp, by change u.reg 10#5 = v.reg 10#5; rw [abiL.lhs, abiR.lhs, sp],
      by change u.reg 11#5 = v.reg 11#5; rw [abiL.rhs, abiR.rhs, sp],
      by change u.reg 12#5 = v.reg 12#5; rw [abiL.output, abiR.output, sp], abiL.link.trans abiR.link.symm⟩
  obtain ⟨x, y, nextL, nextR, g, stepL, stepR, valL, valR, nG, _, _⟩ :=
    add_pair paired (j.addLinkOutside abiL) (k.addLinkOutside abiR)
      (Addition.contained abiL il) (Addition.contained abiR ir)
      envL envR (tickL + (pre ++ f).length) (tickR + (pre ++ f).length) mL mR
      (boardL.of_system (fun reg h => (j.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (k.run.system reg h).trans (right.run.system reg h).symm))
      j.run.state k.run.state
  have keep {base root u x} {call : PointAdd.RISCV64.Call (Addition.addBase base)}
      (entry : call.cpu = u) (loc : Locals root u) (res : PointAdd.RISCV64.ReferenceResult call x) :
      Locals root x := by
    have save := res.saved
    rw [entry] at save
    exact ⟨res.stack.trans (congrArg (fun z : CPU => z.reg 2#5) entry |>.trans loc.1),
      (save ⟨1,by decide⟩).trans loc.2.1, (save ⟨2,by decide⟩).trans loc.2.2.1,
      (save ⟨3,by decide⟩).trans loc.2.2.2.1, (save ⟨4,by decide⟩).trans loc.2.2.2.2⟩
  have out_eq {base root u x} {call : PointAdd.RISCV64.Call (Addition.addBase base)}
      (entry : call.cpu = u) (args : Addition.ABI base root u)
      (res : PointAdd.RISCV64.ReferenceResult call x) : output call.cpu x = sumPoint x := by
    simp only [output, outputRegion, sumPoint, entry, args.output, res.stack, entry]
  have kl := keep (rfl : cl.cpu = u) j.locals valL
  have kr := keep (rfl : cr.cpu = v) k.locals valR
  have vl := valL.coordinates
  have vr := valR.coordinates
  rw [out_eq (rfl : cl.cpu = u) abiL valL, show input cl.cpu = input u from rfl,
    show rightInput cl.cpu = rightInput u from rfl, inL, negInL] at vl
  rw [out_eq (rfl : cr.cpu = v) abiR valR, show input cr.cpu = input v from rfl,
    show rightInput cr.cpu = rightInput v from rfl, inR, negInR] at vr
  exact ⟨f ++ g, nextL, nextR, x, y,
    by simpa only [List.append_assoc] using j.advance stepL kl valL.platform,
    by simpa only [List.append_assoc] using k.advance stepR kr valR.platform,
    valL.pc.trans abiL.link, valR.pc.trans abiR.link,
    ⟨(out_eq (rfl : cl.cpu = u) abiL valL) ▸ valL.valid, vl⟩,
    ⟨(out_eq (rfl : cr.cpu = v) abiR valR) ▸ valR.valid, vr⟩, by simp only [List.length_append]; omega⟩

end Crypto.Ed25519.Verify.RISCV64
