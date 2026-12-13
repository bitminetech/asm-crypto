import Proofs.Ed25519Verify.RISCV64HashPrefix
import Proofs.Ed25519Sign.RISCV64ReduceSchedule

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.ScalarReduce.RISCV64 (Invocation Result poolRegion scopeAt instructionCount)
open Crypto.Ed25519.ScalarReduce (modulusWords)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem Dispatch.reduceABI {base root before after} (d : Dispatch .reduce base before after)
    (loc : Locals root before) : Reduce.ABI base root after := by
  have a0 : after.reg 10 = before.reg 2 + 384#64 := congrArg Prod.fst d.args
  have a1 : after.reg 11 = before.reg 2 + 448#64 := congrArg (fun r => r.2.1) d.args
  exact ⟨d.pc, (d.locals loc).1, a0.trans (congrArg (· + 384#64) (d.keep 2 (by decide)).symm),
    a1.trans (congrArg (· + 448#64) (d.keep 2 (by decide)).symm), d.returnAddress⟩

def WorkCursor.reduceInput {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s) :
    Reduce.Input base root s (workScope root scope) := by
  have apart {r : Region} (inside : ∀ p, r.Contains p → text.Contains p) : (rootFrame root).Disjoint r :=
    fun p h => q.key.caller.codeApart p ⟨h.1, inside p h.2⟩
  have stack := apart q.linked.poolInside
  have flag : (flagArea root).Disjoint (poolRegion (Reduce.reduceBase base)) :=
    fun p h => q.key.flagText p ⟨h.1, q.linked.poolInside p h.2⟩
  refine ⟨c.stack, q.key.caller.aligned, fun k => c.code (q.linked.reduce k) (q.linked.reduceInside k),
    fun k p h => q.holdsText p (q.linked.reduceInside k p h),
    fun k => apart (q.linked.reduceInside k),
    c.read q.linked.pool stack flag, stack, ?_, fun _ => Or.inl⟩
  intro i
  exact (c.keepsWord q.linked.pool stack flag (8 * i.val)
    (by change _ ≤ 136; have := i.isLt; omega)).trans (q.linked.poolWords i)

theorem reduce_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (abiL : Reduce.ABI base s l) (abiR : Reduce.ABI base t r) (same : SamePublic a b)
    (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR, ∃ (callL callR : Invocation (Reduce.reduceBase base)),
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      callL.cpu = l ∧ callR.cpu = r ∧ Result callL outL ∧ Result callR outR ∧
      outL.pc = base + 230#64 ∧ outR.pc = base + 230#64 ∧ ev.length = instructionCount ∧
      (∀ p, (workScope s scopeL).protected p → ¬(scopeAt (Reduce.reduceBase base) l).exclusive p →
        outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, (workScope t scopeR).protected p → ¬(scopeAt (Reduce.reduceBase base) r).exclusive p →
        outR.mem.cells p = r.mem.cells p) := by
  let la := left.reduceInput.admit abiL
  let ra := right.reduceInput.admit abiR
  have sp : l.reg 2#5 = r.reg 2#5 := by rw [abiL.stack, abiR.stack, same.decode.stack]
  have public' : Crypto.Ed25519.ScalarReduce.RISCV64.SamePublic la.cpu ra.cpu :=
    ⟨sp, by change l.reg 10#5 = r.reg 10#5; rw [abiL.input, abiR.input, sp],
      by change l.reg 11#5 = r.reg 11#5; rw [abiL.output, abiR.output, sp],
      abiL.returns.trans abiR.returns.symm⟩
  have insideL := left.reduceInput.contained abiL
  have insideR := right.reduceInput.contained abiR
  obtain ⟨ev, nextL, nextR, outL, outR, runL, runR, stateL, stateR, sysL, sysR, valL, valR, ownL, ownR, cost⟩ :=
    Crypto.Ed25519.Sign.RISCV64.Reduce.paired la ra public' insideL insideR
      (left.reduceInput.placement abiL la.holds_text) (right.reduceInput.placement abiR ra.holds_text)
      envL envR (tickL + pre.length) (tickR + pre.length) nowL nowR boardL boardR left.run.state right.run.state
  have stepL : Progress (workScope s scopeL) envL (tickL + pre.length) nowL l ev nextL outL :=
    ⟨runL, stateL, sysL, fun e he d hd => insideL.access (ownL e he d hd)⟩
  have stepR : Progress (workScope t scopeR) envR (tickR + pre.length) nowR r ev nextR outR :=
    ⟨runR, stateR, sysR, fun e he d hd => insideR.access (ownR e he d hd)⟩
  have abi {c : Invocation (Reduce.reduceBase base)} {out} (v : Result c out) : KeepsPlatform c.cpu out := by
    intro r h
    rcases h with rfl | rfl
    · exact v.globalPointer
    · exact v.threadPointer
  refine ⟨ev, nextL, nextR, outL, outR, la, ra,
    left.advance stepL (left.locals.childReturn valL.stack valL.callee) (abi valL),
    right.advance stepR (right.locals.childReturn valR.stack valR.callee) (abi valR),
    rfl, rfl, valL, valR, valL.pc.trans abiL.returns, valR.pc.trans abiR.returns, cost, ?_, ?_⟩
  · intro p held apart
    exact runL.keepsCell held (fun e he op ho writing => apart ((ownL e he op ho).2.1 p writing))
  · intro p held apart
    exact runR.keepsCell held (fun e he op ho writing => apart ((ownR e he op ho).2.1 p writing))

end Crypto.Ed25519.Verify.RISCV64
