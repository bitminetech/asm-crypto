import Proofs.SHA512Blocks.X86OrdinaryFinalCompressTrace

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512OneShot.X86_64 (lengthRead_effect length_keepsReg)
open Crypto.Ed25519.PublicKey.X86_64 (callerReturn_tracePublic)

private theorem lengthWrittenControl {base s m extent a} (caller : CallerEntry base s m extent a) :
    let f := arbitraryFinalEntry s (ordinaryLength m)
    let ready := finalLengthSite f (ordinaryLength m)
    let after := lengthWords ready
    after.ms = none ∧ after.rip = base + 496#64 + 146#64 ∧ after.regs.get .rsp = s.regs.get .rsp - 328#64 := by
  let f := arbitraryFinalEntry s (ordinaryLength m)
  let ready := finalLengthSite f (ordinaryLength m)
  let after := lengthWords ready
  have args := ordinaryLengthInput caller
  have count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = ordinaryLength m := by
    rw [show ready.regs.get .rbx = _ from args.context]
    exact args.count
  have read := lengthRead_effect ready args.live (ordinaryLength m) count
  have write := finalLengthStore_effect (finalLengthReady ready) read.live
  have eq : after = finalLengthDone ready := rfl
  refine ⟨(congrArg Cpu.ms eq).trans write.live, ?_, (congrArg (fun q : Cpu => q.regs.get .rsp) eq).trans
    ((length_keepsReg ready args.live (ordinaryLength m) count .rsp (by decide) (by decide)).trans args.stack)⟩
  change after.rip = _
  rw [eq]
  change (run finalLengthStore (finalLengthReady ready)).rip = _
  rw [write.pc, read.pc, show ready.rip = _ from args.pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryLastMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (output : s.regs.get .rsi = t.regs.get .rsi) :
    let u := finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    let v := finalLengthSite (arbitraryFinalEntry t (ordinaryLength n)) (ordinaryLength n)
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) u events (finalEmitted u) ∧
      LinkedReplay base (logicalAuthority base t n extentT) v events (finalEmitted v) ∧ events.length ≤ 10140 := by
  let u := finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  let v := finalLengthSite (arbitraryFinalEntry t (ordinaryLength n)) (ordinaryLength n)
  have readyS := ordinaryLengthInput left
  have readyT := ordinaryLengthInput right
  have lastS := ordinaryLastDispatch left
  have lastT := ordinaryLastDispatch right
  have samePC := readyS.pc.trans readyT.pc.symm
  have context := readyS.context.trans ((congrArg (fun p : Val => p - 264#64) stack).trans readyT.context.symm)
  have buffer := readyS.buffer.trans ((congrArg (fun p : Val => p - 192#64) stack).trans readyT.buffer.symm)
  have lengthObs : blockObservation finalLengthCode u = blockObservation finalLengthCode v := by
    rw [length_observed u readyS.live, length_observed v readyT.live, samePC, context, buffer]
  obtain ⟨_, lengthS, lengthT, nLength⟩ := matchedFragment (finalFetch base) lastS.length lastT.length lengthObs
  obtain ⟨liveS, pcS, spS⟩ := lengthWrittenControl left
  obtain ⟨liveT, pcT, spT⟩ := lengthWrittenControl right
  have afterSP := spS.trans ((congrArg (fun p : Val => p - 328#64) stack).trans spT.symm)
  obtain ⟨_, compS, compT, nComp⟩ := ordinaryDigestCallMatched left right stack liveS liveT
    (pcS.trans pcT.symm) afterSP lastS.dispatch lastT.dispatch lastS.compression lastT.compression
  have outS := ordinaryFinalEmit left
  have outT := ordinaryFinalEmit right
  have state := outS.state.trans ((congrArg (fun p : Val => p - 264#64) stack).trans outT.state.symm)
  have dest := outS.target.trans (output.trans outT.target.symm)
  obtain ⟨_, emitS, emitT, nEmit⟩ := matchedFragment (finalFetch base) outS.emit outT.emit
    (finalEmit_observedMatch outS.live outT.live (outS.pc.trans outT.pc.symm) state dest)
  refine ⟨_, (lengthS.append compS).append emitS, (lengthT.append compT).append emitT, ?_⟩
  have lengths : finalLengthCode.length = 8 := by decide +kernel
  have emits : finalEmitCode.length = 24 := by decide +kernel
  simp only [List.length_append, nLength, nEmit, lengths, emits]
  omega

end Crypto.SHA512Blocks.X86_64.Caller
