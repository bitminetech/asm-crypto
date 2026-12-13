import Proofs.Ed25519Verify.RISCV64AcceptPrefix

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointMul.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (MultiplierText)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem WorkCursor.multiplyText {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s) :
    MultiplierText (Multiply.mulBase base) s := by
  let orig := q.linked.multiply
  have inside {p} (h : (coefficientRegion (Multiply.mulBase base)).Contains p) :=
    q.linked.multiplyInside p (.inr h)
  have same (p) (hp : (coefficientRegion (Multiply.mulBase base)).Contains p) :=
    c.fixed p (q.key.caller.holds _ (inside hp))
      (fun h => q.key.caller.codeApart _ ⟨h, inside hp⟩)
      (fun h => q.key.flagText _ ⟨h, inside hp⟩)
  refine ⟨c.code orig.text (fun p h => q.linked.multiplyInside p (.inl (.inl h))),
    c.code orig.add (fun p h => q.linked.multiplyInside p (.inl (.inr (.inl h)))),
    c.code orig.double (fun p h => q.linked.multiplyInside p (.inl (.inr (.inr (.inl h))))),
    (fun op => c.code (orig.addField op) (fun p h => q.linked.multiplyInside p (.inl (.inr (.inr (.inr (.inl ⟨op, by cases op <;> exact h⟩))))))),
    (fun op => c.code (orig.doubleField op) (fun p h => q.linked.multiplyInside p (.inl (.inr (.inr (.inr (.inr ⟨op, by cases op <;> exact h⟩))))))),
    orig.coefficient, ?_, ?_⟩
  · intro p hp
    rw [Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ (fun i hi => by
      have zero : i = 0 := by omega
      simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same p hp)]
    exact orig.coefficientRead p hp
  · intro i
    have hp := caller_region_contains_offset _ orig.coefficient.noWrap i.val i.isLt
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (same _ hp))).trans (orig.coefficientLoaded i)

theorem multiply_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre slot}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (abiL : Multiply.ABI slot base s l) (abiR : Multiply.ABI slot base t r)
    (inputL : Multiply.Input slot base s l (workScope s scopeL))
    (inputR : Multiply.Input slot base t r (workScope t scopeR))
    (sp : s.reg 2#5 = t.reg 2#5)
    (scalar : l.reg 10#5 = r.reg 10#5) (point : l.reg 11#5 = r.reg 11#5)
    (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      ReferenceResult (Multiply.admit abiL inputL) outL ∧
      ReferenceResult (Multiply.admit abiR inputR) outR ∧
      outL.pc = base + BitVec.ofNat 64 slot.link ∧ outR.pc = base + BitVec.ofNat 64 slot.link ∧
      ev.length ≤ instructionBound ∧
      (∀ p, (workScope s scopeL).protected p → ¬(stackRegion l).Contains p → ¬(outputRegion l).Contains p →
        outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, (workScope t scopeR).protected p → ¬(stackRegion r).Contains p → ¬(outputRegion r).Contains p →
        outR.mem.cells p = r.mem.cells p) := by
  let la := Multiply.admit abiL inputL
  let ra := Multiply.admit abiR inputR
  have stack : l.reg 2#5 = r.reg 2#5 := by rw [abiL.sp, abiR.sp, sp]
  have dest : l.reg 12#5 = r.reg 12#5 := by rw [abiL.output, abiR.output, stack]
  have public' : PointMul.RISCV64.SamePublic la ra := ⟨stack, scalar, point, dest, abiL.link.trans abiR.link.symm⟩
  have insideL := Multiply.contained abiL inputL
  have insideR := Multiply.contained abiR inputR
  obtain ⟨outL, outR, nextL, nextR, ev, count, runL, runR, stateL, stateR, sysL, sysR,
    valL, valR, ownL, ownR⟩ := Multiply.paired la ra public' insideL insideR envL envR
      (tickL + pre.length) (tickR + pre.length) nowL nowR boardL boardR left.run.state right.run.state
  have progL : Progress (workScope s scopeL) envL (tickL + pre.length) nowL l ev nextL outL :=
    ⟨runL, stateL, sysL, fun e he op ho => insideL.access (ownL e he op ho)⟩
  have progR : Progress (workScope t scopeR) envR (tickR + pre.length) nowR r ev nextR outR :=
    ⟨runR, stateR, sysR, fun e he op ho => insideR.access (ownR e he op ho)⟩
  refine ⟨ev, nextL, nextR, outL, outR,
    left.advance progL (left.locals.childReturn valL.stack valL.saved) valL.platform,
    right.advance progR (right.locals.childReturn valR.stack valR.saved) valR.platform,
    valL, valR, valL.pc.trans abiL.link, valR.pc.trans abiR.link, count, ?_, ?_⟩
  · intro p hp noFrame noOutput
    apply runL.keepsCell hp
    intro e he op ho writes
    exact ((ownL e he op ho).2.1 p writes).elim noFrame noOutput
  · intro p hp noFrame noOutput
    apply runR.keepsCell hp
    intro e he op ho writes
    exact ((ownR e he op ho).2.1 p writes).elim noFrame noOutput

end Crypto.Ed25519.Verify.RISCV64
