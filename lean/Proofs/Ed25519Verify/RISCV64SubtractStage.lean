import Proofs.Ed25519Verify.RISCV64DigestStage
import Proofs.Ed25519Verify.RISCV64SubAdmission

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.Sub.RISCV64 (SameAddress localClobbers)
open Crypto.Ed25519.Sub.RISCV64.Standard (Invocation Result codeRegion callScope resultAddr leftAddr rightAddr)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Base.ByteOrder (ofLE toLE_ofLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 750000

def Subtract.Slot.stage : Subtract.Slot → Stage
  | .x => .negateX
  | .t => .negateT

theorem Dispatch.subtractABI {base root before after} {kind : Subtract.Slot}
    (d : Dispatch kind.stage base before after) (loc : Locals root before) :
    Subtract.ABI kind base root after := by
  have x : after.reg 10#5 = (kind.stage.args before).1 := congrArg Prod.fst d.args
  have y : after.reg 11#5 = (kind.stage.args before).2.1 := congrArg (fun p => p.2.1) d.args
  have z : after.reg 12#5 = (kind.stage.args before).2.2 := congrArg (fun p => p.2.2) d.args
  have sp := d.keep 2 (by decide)
  refine ⟨?_, (d.locals loc).1, ?_, ?_, ?_, ?_⟩
  · cases kind <;> exact d.pc
  · cases kind <;> exact x.trans (congrArg (· + 576#64) sp.symm)
  · cases kind <;> exact y.trans (congrArg (· + _) sp.symm)
  · cases kind <;> exact z.trans sp.symm
  · cases kind <;> exact d.returnAddress

private theorem WorkCursor.subInput {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s) :
    Subtract.Input base root s (workScope root scope) := by
  refine ⟨q.key.caller.aligned, c.stack, c.code q.linked.subtract q.linked.subtractInside, ?_,
    (fun p h => q.holdsText p (q.linked.subtractInside p h)),
    (fun p h => q.key.caller.codeApart p ⟨h.1, q.linked.subtractInside p h.2⟩), fun _ => Or.inl⟩
  have changed : s.mem.read16 (Subtract.subtractBase base + 198#64) =
      root.mem.read16 (Subtract.subtractBase base + 198#64) := by
    have each (j : Fin 2) :
        s.mem.read8 (Subtract.subtractBase base + 198#64 + BitVec.ofNat 64 j.val) =
          root.mem.read8 (Subtract.subtractBase base + 198#64 + BitVec.ofNat 64 j.val) := by
      apply Crypto.ARM64.Imported.read8_of_cell
      let p := Subtract.subtractBase base + 198#64 + BitVec.ofNat 64 j.val
      have hp : (codeRegion (Subtract.subtractBase base)).Contains p := by
        dsimp only [p]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset (codeRegion (Subtract.subtractBase base)) q.linked.subtract.ram.noWrap (198 + j.val) (by
          have := j.isLt; change 198 + j.val < 200; omega)
      apply c.fixed _ (q.key.caller.holds _ (q.linked.subtractInside _ hp))
      · exact fun h => q.key.caller.codeApart _ ⟨h, q.linked.subtractInside _ hp⟩
      · exact fun h => q.key.flagText _ ⟨h, q.linked.subtractInside _ hp⟩
    unfold Arm64.Memory.read16
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      congrArg₂ BitVec.append (each ⟨1, by decide⟩) (each ⟨0, by decide⟩)
  exact changed.trans q.linked.subtractSuffix

private theorem subValue {base : Addr} {call : Invocation base} {out : CPU} (r : Result call out) :
    fieldAt out (resultAddr call.cpu) =
      Sub.reference (fieldAt call.cpu (leftAddr call.cpu)) (fieldAt call.cpu (rightAddr call.cpu)) := by
  refine (toLE_ofLE _).symm.trans ?_
  rw [show ofLE (fieldAt out (resultAddr call.cpu)) = _ from r.exactRepresentative]
  rfl

private theorem keepSub {base : Addr} {call : Invocation base} {out : CPU} (r : Result call out) :
    out.reg 2#5 = call.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      call.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧ KeepsPlatform call.cpu out := by
  exact ⟨r.saved 2 (by decide), fun i => r.saved _ (by fin_cases i <;> decide),
    fun _ h => by rcases h with rfl | rfl <;> exact r.saved _ (by decide)⟩

theorem subtract_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre} (kind : Subtract.Slot)
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + BitVec.ofNat 64 kind.stage.start)
    (pcR : r.pc = base + BitVec.ofNat 64 kind.stage.start)
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + BitVec.ofNat 64 kind.link ∧ outR.pc = base + BitVec.ofNat 64 kind.link ∧
      fieldAt outL (outL.reg 2#5) = Sub.reference (fieldAt l (l.reg 2#5 + 576#64))
        (fieldAt l (l.reg 2#5 + BitVec.ofNat 64 kind.argument)) ∧
      fieldAt outR (outR.reg 2#5) = Sub.reference (fieldAt r (r.reg 2#5 + 576#64))
        (fieldAt r (r.reg 2#5 + BitVec.ofNat 64 kind.argument)) ∧
      (∀ p, (workScope s scopeL).protected p → ¬(regionSlice (rootFrame s) 1280 32).Contains p →
        outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, (workScope t scopeR).protected p → ¬(regionSlice (rootFrame t) 1280 32).Contains p →
        outR.mem.cells p = r.mem.cells p) ∧ ev.length ≤ 62 := by
  obtain ⟨setup, currentL, currentR, u, v, leftJ, rightJ, dL, dR, cellsL, cellsR, front⟩ :=
    dispatch_pair left right kind.stage pcL pcR boardL boardR
  have al := dL.subtractABI left.locals
  have ar := dR.subtractABI right.locals
  let il := leftJ.subInput
  let ir := rightJ.subInput
  let la := Subtract.admit al il
  let ra := Subtract.admit ar ir
  have sp : u.reg 2#5 = v.reg 2#5 := by rw [al.sp, ar.sp, same.decode.stack]
  have public' : SameAddress la.cpu ra.cpu :=
    ⟨al.pc.trans ar.pc.symm, sp, al.link.trans ar.link.symm, al.output.trans (sp.trans ar.output.symm),
      by change u.reg 10#5 = v.reg 10#5; rw [al.lhs, ar.lhs, sp],
      by change u.reg 11#5 = v.reg 11#5; rw [al.rhs, ar.rhs, sp]⟩
  obtain ⟨outL, outR, nextL, nextR, tail, stepL, stepR, resL, resR, count, memL, memR⟩ :=
    sub_pair la ra public' (Subtract.contained al il) (Subtract.contained ar ir)
      (Subtract.placement al il) (Subtract.placement ar ir) envL envR
      (tickL + (pre ++ setup).length) (tickR + (pre ++ setup).length) currentL currentR
      (boardL.of_system (fun i hi => (leftJ.run.system i hi).trans (left.run.system i hi).symm))
      (boardR.of_system (fun i hi => (rightJ.run.system i hi).trans (right.run.system i hi).symm))
      leftJ.run.state rightJ.run.state
  have liveL := keepSub resL
  have liveR := keepSub resR
  have finishL := leftJ.advance stepL (leftJ.locals.childReturn liveL.1 liveL.2.1) liveL.2.2
  have finishR := rightJ.advance stepR (rightJ.locals.childReturn liveR.1 liveR.2.1) liveR.2.2
  have value {scope root text} {q : EntryInput base scope root text}
      {before mid out : CPU} (origin : Locals root before) (here : Locals root mid)
      (ram : RAMWindow (rootFrame root).base 2000) (abi : Subtract.ABI kind base root mid)
      {call : Invocation (Subtract.subtractBase base)} (cpu : call.cpu = mid)
      (res : Result call out)
      (keep : ∀ p, (workScope root scope).protected p → mid.mem.cells p = before.mem.cells p) :
      fieldAt out (out.reg 2#5) = Sub.reference (fieldAt before (before.reg 2#5 + 576#64))
        (fieldAt before (before.reg 2#5 + BitVec.ofNat 64 kind.argument)) := by
    have h := subValue res
    rw [cpu, resultAddr, leftAddr, rightAddr, abi.output, abi.lhs, abi.rhs] at h
    have sp : out.reg 2#5 = mid.reg 2#5 := (res.saved 2 (by decide)).trans (congrArg (fun r : CPU => r.reg 2#5) cpu)
    rw [sp, h, slotField_eq 576 here.1 origin.1 ram (by decide) (fun p hp =>
      keep _ (q.holdsWork _ (slot_contains ram (by decide) hp))),
      slotField_eq kind.argument here.1 origin.1 ram (by cases kind <;> decide) (fun p hp =>
      keep _ (q.holdsWork _ (slot_contains ram (by cases kind <;> decide) hp)))]
  have frame {scope : BorrowScope} {root before mid out : CPU} (abi : Subtract.ABI kind base root mid)
      (keep : ∀ p, (workScope root scope).protected p → mid.mem.cells p = before.mem.cells p)
      (rest : ∀ p, (workScope root scope).protected p → ¬(callScope (Subtract.subtractBase base) mid).exclusive p →
        out.mem.cells p = mid.mem.cells p) :
      ∀ p, (workScope root scope).protected p → ¬(regionSlice (rootFrame root) 1280 32).Contains p →
        out.mem.cells p = before.mem.cells p :=
    fun p hp h => (rest p hp (fun hit => h ((Subtract.geometry abi).2.2 ▸ hit))).trans (keep p hp)
  rw [List.append_assoc] at finishL finishR
  exact ⟨setup ++ tail, nextL, nextR, outL, outR, finishL, finishR, resL.returnPc.trans al.link, resR.returnPc.trans ar.link,
    value (q := a) left.locals leftJ.locals left.stack.ram al rfl resL cellsL,
    value (q := b) right.locals rightJ.locals right.stack.ram ar rfl resR cellsR,
    frame al cellsL memL, frame ar cellsR memR, by rw [List.length_append]; omega⟩

end Crypto.Ed25519.Verify.RISCV64
