import Proofs.SHA512Final.X86PublicExtra
import Proofs.SHA512Blocks.X86OrdinaryCallTrace

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Blocks.X86_64.Caller
open Crypto.SHA512Block.X86_64
open Crypto.SHA512OneShot.X86_64 (lengthRead_effect length_keepsReg)
open Crypto.Ed25519.PublicKey.X86_64 (callerReturn_tracePublic)

private theorem lengthWrittenControl {base s input a} (caller : BorrowEntry base a s input) :
    let ready := lengthReady s input
    let after := lengthWords ready
    after.ms = none ∧ after.rip = base + 146#64 ∧ after.regs.get .rsp = s.regs.get .rsp - 56#64 := by
  let ready := lengthReady s input
  let after := lengthWords ready
  have args := length_ready caller
  have count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = input.count := by
    rw [show ready.regs.get .rbx = _ from args.state]
    exact args.count
  have read := lengthRead_effect ready args.live (input.count) count
  have write := finalLengthStore_effect (finalLengthReady ready) read.live
  have eq : after = finalLengthDone ready := rfl
  refine ⟨(congrArg Cpu.ms eq).trans write.live, ?_, (congrArg (fun q : Cpu => q.regs.get .rsp) eq).trans
    ((length_keepsReg ready args.live (input.count) count .rsp (by decide) (by decide)).trans args.stack)⟩
  change after.rip = _
  rw [eq]
  change (run finalLengthStore (finalLengthReady ready)).rip = _
  rw [write.pc, read.pc, show ready.rip = _ from args.pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem last_matched {base s t x y a b}
    (left : ReturnEntry base a s x) (right : ReturnEntry base b t y)
    (rightsS : BlocksAuthority base a s) (rightsT : BlocksAuthority base b t)
    (pub : PublicEntry s t x y) :
    ∃ events, LinkedReplay base a (lengthReady s x) events (emitted s x) ∧
      LinkedReplay base b (lengthReady t y) events (emitted t y) ∧ events.length ≤ 10140 := by
  let u := lengthReady s x
  let v := lengthReady t y
  have readyS := length_ready left.toBorrowEntry
  have readyT := length_ready right.toBorrowEntry
  have lastS := last_dispatch left.toBorrowEntry
  have lastT := last_dispatch right.toBorrowEntry
  have samePC := readyS.pc.trans readyT.pc.symm
  have context := readyS.state.trans (pub.ctx.trans readyT.state.symm)
  have buffer := readyS.buffer.trans ((congrArg (fun p : Val => p + 72#64) pub.ctx).trans readyT.buffer.symm)
  have lengthObs : blockObservation finalLengthCode u = blockObservation finalLengthCode v := by
    rw [length_observed u readyS.live, length_observed v readyT.live, samePC, context, buffer]
  obtain ⟨_, lengthS, lengthT, nLength⟩ := matchedFragment (final_fetch base) lastS.encoding lastT.encoding lengthObs
  obtain ⟨liveS, pcS, spS⟩ := lengthWrittenControl left.toBorrowEntry
  obtain ⟨liveT, pcT, spT⟩ := lengthWrittenControl right.toBorrowEntry
  have afterSP := spS.trans ((congrArg (fun p : Val => p - 56#64) pub.stack).trans spT.symm)
  obtain ⟨_, compS, compT, nComp⟩ := digest_call_matched left right rightsS rightsT pub liveS liveT
    (pcS.trans pcT.symm) afterSP lastS.placed lastT.placed lastS.borrow lastT.borrow
  have outS := digest_ready left.toDigestEntry
  have outT := digest_ready right.toDigestEntry
  have state := outS.state.trans (pub.ctx.trans outT.state.symm)
  have dest := outS.output.trans (pub.output.trans outT.output.symm)
  obtain ⟨_, emitS, emitT, nEmit⟩ := matchedFragment (final_fetch base) outS.emission outT.emission
    (finalEmit_observedMatch outS.live outT.live (outS.pc.trans outT.pc.symm) state dest)
  refine ⟨_, (lengthS.append compS).append emitS, (lengthT.append compT).append emitT, ?_⟩
  have lengths : finalLengthCode.length = 8 := by decide +kernel
  have emits : finalEmitCode.length = 24 := by decide +kernel
  simp only [List.length_append, nLength, nEmit, lengths, emits]
  omega

private theorem finalRestore_observed {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation finalRestoreCode s = blockObservation finalRestoreCode t := by
  have next (u : Cpu) (live : u.ms = none) : (step zeroStatus u).rip = u.rip + 5#64 := by
    simp [zeroStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setRip, Cpu.setReg]
  have vs := statusView s ls
  have vt := statusView t lt
  change (s.rip, zeroStatus, []) :: blockObservation _ (step zeroStatus s) =
    (t.rip, zeroStatus, []) :: blockObservation _ (step zeroStatus t)
  rw [ordinaryScalarObs, ordinaryScalarObs, pc]
  congr 1
  exact callerReturn_tracePublic 8 4
    ((next s ls).trans ((congrArg (· + 5#64) pc).trans (next t lt).symm))
    (vs.2.1.trans (sp.trans vt.2.1.symm)) vs.1 vt.1

set_option maxRecDepth 8192 in
theorem return_matched {base s t x y a b}
    (left : ReturnEntry base a s x) (right : ReturnEntry base b t y)
    (pub : PublicEntry s t x y) :
    ∃ events, LinkedReplay base a (emitted s x) events (done s x) ∧
      LinkedReplay base b (emitted t y) events (done t y) ∧ events.length ≤ 16 := by
  have l := restore_final left
  have r := restore_final right
  have sp := l.beforeSP.trans ((congrArg (· - 56#64) pub.stack).trans r.beforeSP.symm)
  obtain ⟨events, first, second, count⟩ := matchedFragment (final_fetch base) l.placement r.placement
    (finalRestore_observed l.beforeLive r.beforeLive (l.beforePC.trans r.beforePC.symm) sp)
  exact ⟨events, first, second, count ▸ (by decide +kernel)⟩

end Crypto.SHA512Final.X86_64
