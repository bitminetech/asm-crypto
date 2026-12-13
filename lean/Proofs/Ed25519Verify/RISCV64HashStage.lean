import Proofs.Ed25519Verify.RISCV64HashResources

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.Hash.RISCV64 (NativeCall PublicCall ScheduledResult prefixRegion digestRegion fullFrame)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.Poly1305.RISCV64 (dataEvents)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem WorkCursor.dispatch {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s) (stage : Stage)
    (pc : s.pc = base + BitVec.ofNat 64 stage.start) (board : ScalarBoard now) :
    ∃ next out,
      WorkCursor q env tick m begin (ev ++ observePolyCode stage.code s) next out ∧ Dispatch stage base s out ∧
      (∀ p, (workScope root scope).protected p → out.mem.cells p = s.mem.cells p) ∧
      (observePolyCode stage.code s).length ≤ 7 := by
  have even : base.toNat % 2 = 0 := by have := q.key.caller.aligned; omega
  obtain ⟨next, out, step, args, _⟩ := stage_run stage c.wrapper q.holdsWorkText pc even
    env (tick + ev.length) now board c.run.state
  have platform : KeepsPlatform s out := by
    intro r h
    rcases h with rfl | rfl <;> exact args.keep _ (by decide)
  refine ⟨next, out, c.advance step (args.locals c.locals) platform, args, ?_,
    by rw [observePolyCode_length]; cases stage <;> decide +kernel⟩
  intro p hold
  apply step.ran.keepsCell hold
  intro e seen a used writes
  have h := writeInData seen used writes
  have empty : ∀ (which : Stage) (u : CPU), dataEvents which.code u = [] := by
    intro which u
    cases which <;> rfl
  rw [empty] at h
  exact List.not_mem_nil h

theorem Dispatch.hashABI {base root before after} (d : Dispatch .hash base before after)
    (loc : Locals root before) (table : before.reg 28#5 = base + 0x1728#64) :
    Hash.ABI base root after := by
  obtain ⟨a0, a1, a2⟩ : after.reg 10 = before.reg 2 + 480#64 ∧
      after.reg 11 = before.reg 28 + 272#64 ∧ after.reg 12 = before.reg 9 := by
    have h := d.args
    exact ⟨congrArg Prod.fst h, congrArg (fun x => x.2.1) h, congrArg (fun x => x.2.2) h⟩
  refine ⟨d.pc, (d.locals loc).1, a0.trans ?_, a1.trans ?_, a2.trans loc.2.2.1,
    (d.hashOutput rfl).trans ?_, d.returnAddress⟩
  · exact congrArg (· + _) (d.keep 2 (by decide)).symm
  · change before.reg 28#5 + 272#64 = _
    rw [table, BitVec.add_assoc]
    rfl
  · exact congrArg (· + _) (d.keep 2 (by decide)).symm

theorem hash_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (abiL : Hash.ABI base s l) (abiR : Hash.ABI base t r) (same : SamePublic a b)
    (pfxL pfxR : ByteArray) (sizeL : pfxL.size = 64) (sizeR : pfxR.size = 64)
    (valueL : ∀ i : Fin pfxL.size, l.mem.read8 (l.reg 10#5 + BitVec.ofNat 64 i.val) = pfxL[i.val]!.toBitVec)
    (valueR : ∀ i : Fin pfxR.size, r.mem.read8 (r.reg 10#5 + BitVec.ofNat 64 i.val) = pfxR[i.val]!.toBitVec)
    (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + 222#64 ∧ outR.pc = base + 222#64 ∧
      (∀ i : Fin 64, outL.mem.read8 ((l.reg 2#5 + 384#64) + BitVec.ofNat 64 i.val) =
        (Crypto.Reference.Ed25519HashRFC.reference pfxL a.message.bytes).2[i.val].toBitVec) ∧
      (∀ i : Fin 64, outR.mem.read8 ((r.reg 2#5 + 384#64) + BitVec.ofNat 64 i.val) =
        (Crypto.Reference.Ed25519HashRFC.reference pfxR b.message.bytes).2[i.val].toBitVec) ∧
      ev.length ≤ 20000 * a.message.bytes.size + 1365600 ∧
      (∀ p, (workScope s scopeL).protected p → ¬(fullFrame l).Contains p → ¬(digestRegion l).Contains p →
        outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, (workScope t scopeR).protected p → ¬(fullFrame r).Contains p → ¬(digestRegion r).Contains p →
        outR.mem.cells p = r.mem.cells p) := by
  let la := Hash.admit abiL left.hashLayout left.hashText pfxL sizeL valueL
  let ra := Hash.admit abiR right.hashLayout right.hashText pfxR sizeR valueR
  have segment : l.reg 2#5 = r.reg 2#5 := by rw [abiL.sp, abiR.sp, same.decode.stack]
  have ptr : l.reg 10#5 = r.reg 10#5 := by rw [abiL.prefixPtr, abiR.prefixPtr, segment]
  have len : l.reg 11#5 = r.reg 11#5 := abiL.lengthPtr.trans abiR.lengthPtr.symm
  have msg : l.reg 12#5 = r.reg 12#5 := by rw [abiL.messagePtr, abiR.messagePtr, same.message]
  have dst : l.reg 13#5 = r.reg 13#5 := by rw [abiL.outputPtr, abiR.outputPtr, segment]
  have lnk : l.reg 1#5 = r.reg 1#5 := abiL.link.trans abiR.link.symm
  have public' : PublicCall la.closeCall.toStreamingCall ra.closeCall.toStreamingCall :=
    ⟨segment, ptr, len, msg, dst, lnk, rfl, same.offset, same.length⟩
  have insideL := Hash.contained abiL left.hashLayout left.hashText pfxL sizeL valueL
  have insideR := Hash.contained abiR right.hashLayout right.hashText pfxR sizeR valueR
  obtain ⟨ev, nextL, nextR, outL, outR, runL, runR, resultL, resultR, cost, ownL, ownR⟩ :=
    Hash.paired la ra public' insideL insideR envL envR (tickL + pre.length) (tickR + pre.length)
      nowL nowR boardL boardR left.run.state right.run.state
  refine ⟨ev, nextL, nextR, outL, outR,
    left.advance runL (left.locals.childReturn resultL.abi.stack resultL.abi.saved) resultL.platform,
    right.advance runR (right.locals.childReturn resultR.abi.stack resultR.abi.saved) resultR.platform,
    ?_, ?_, ?_, ?_, cost, ?_, ?_⟩
  · exact resultL.abi.pc.trans abiL.link
  · exact resultR.abi.pc.trans abiR.link
  · intro i
    rw [← abiL.outputPtr]
    exact resultL.digest i
  · intro i
    rw [← abiR.outputPtr]
    exact resultR.digest i
  · intro p hp noFrame noOutput
    apply runL.ran.keepsCell hp
    intro e he op ho writes
    exact ((ownL e he op ho).2.1 p writes).elim noFrame noOutput
  · intro p hp noFrame noOutput
    apply runR.ran.keepsCell hp
    intro e he op ho writes
    exact ((ownR e he op ho).2.1 p writes).elim noFrame noOutput

end Crypto.Ed25519.Verify.RISCV64
