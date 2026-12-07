import Proofs.SHA512Blocks.ARM64OrdinaryLast
import Proofs.SHA512Blocks.ARM64FinalTrace
import Proofs.SHA512Blocks.ARM64FinalPadTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Block.ARM64 (emitDigest blockProgram paddingLoopCode seedMarkerCode zeroTestCode zeroByteCode)
open Crypto.SHA512Blocks.ARM64 (PubliclyAgrees returned)
open Crypto.Poly1305.ARM64 (Replay)

private theorem paddingLoopLength (n : Nat) : (paddingLoopCode n).length = n * 5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have count : (zeroTestCode ++ zeroByteCode).length = 5 := rfl
    rw [paddingLoopCode, List.length_append, ih, count]
    omega

theorem ordinaryPad_trace {base : Word} (a b : Invocation base)
    (length : a.message.bytes.size = b.message.bytes.size) (sp : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.finalStart events
        (Crypto.SHA512OneShot.ARM64.padBlock a.finalStart (a.lengthWord.toNat % 128)) ∧
      LinkedReplay b.finalStart events
        (Crypto.SHA512OneShot.ARM64.padBlock b.finalStart (b.lengthWord.toNat % 128)) ∧ events.length ≤ 700 := by
  let x := ordinaryPaddingSite a
  let y := ordinaryPaddingSite b
  have size : a.lengthWord = b.lengthWord := congrArg (BitVec.ofNat 64) length
  have grants : Crypto.SHA512OneShot.ARM64.PadInput b.finalStart a.lengthWord := size.symm ▸ y.grants
  have pc (c : Invocation base) : c.finalStart.pc = base + 464#64 + 40#64 :=
    (ordinaryPaddingSite c).pc.trans (by rw [BitVec.add_assoc]; rfl)
  have sameStack := x.stack.trans ((congrArg (· - 400#64) sp).trans y.stack.symm)
  have sameContext := x.context.trans ((congrArg (· - 304#64) sp).trans y.context.symm)
  have sameBuffer := x.buffer.trans ((congrArg (fun q : Word => q - 304#64 + 72#64) sp).trans y.buffer.symm)
  obtain ⟨events, p, q⟩ := finalPad_tracePublic a.lengthWord x.grants grants (pc a) (pc b) x.text y.text x.running
    y.running sameStack sameContext sameBuffer
  have forms : (Crypto.SHA512OneShot.ARM64.padTraceCode (a.lengthWord.toNat % 128)).all
      Crypto.Poly1305.ARM64.localInstruction = true :=
    Crypto.SHA512OneShot.ARM64.padTraceCode_local _
  have sameRoute := congrArg (fun n : Word => Crypto.SHA512OneShot.ARM64.padBlock b.finalStart (n.toNat % 128)) size
  refine ⟨events, LinkedReplay.from p (linkLocal forms),
    (congrArg (LinkedReplay b.finalStart events) sameRoute).mp (LinkedReplay.from q (linkLocal forms)), ?_⟩
  rw [p.event_count, Crypto.SHA512OneShot.ARM64.padTraceCode]
  simp only [List.length_append, paddingLoopLength]
  have fixed : seedMarkerCode.length + zeroTestCode.length ≤ 32 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem ordinaryLastCompression_trace {base : Word} (a b : Invocation base) (sp : a.view.sp = b.view.sp) :
    ∃ events, LinkedReplay a.lastCore events (shortReturned a.lastPad) ∧
      LinkedReplay b.lastCore events (shortReturned b.lastPad) ∧ events.length ≤ 16006 := by
  let x := ordinaryLast a
  let y := ordinaryLast b
  let t := a.lastCore
  let u := b.lastCore
  have link (c : Invocation base) : c.lastCore.readReg64 .lr = base + 464#64 + 168#64 :=
    (shortEntry_effect c.lastPad (ordinaryLast c).paddedPC).link
  have same : PubliclyAgrees t u := ⟨
    ⟨x.inputs.pc.trans y.inputs.pc.symm,
     x.inputs.stack.trans ((congrArg (· - 400#64) sp).trans y.inputs.stack.symm),
     x.inputs.data.trans ((congrArg (fun q : Word => q - 304#64 + 72#64) sp).trans y.inputs.data.symm),
     x.inputs.context.trans ((congrArg (· - 304#64) sp).trans y.inputs.context.symm)⟩,
     x.inputs.count.trans y.inputs.count.symm, (link a).trans (link b).symm⟩
  obtain ⟨ops, events, p, q, forms, count⟩ := x.compression.publicTrace y.compression same
  have back (c : Invocation base) : returned c.lastCore (1#64 : Word).toNat = shortReturned c.lastPad := by
    unfold shortReturned Invocation.lastCore
    rfl
  exact ⟨events, (congrArg (LinkedReplay a.lastCore events) (back a)).mp (LinkedReplay.from p (linkLocal forms)),
    (congrArg (LinkedReplay b.lastCore events) (back b)).mp (LinkedReplay.from q (linkLocal forms)), count⟩

set_option maxRecDepth 8192 in
theorem ordinaryDigest_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp) (output : a.view.readReg64 .x1 = b.view.readReg64 .x1) :
    ∃ events, LinkedReplay a.digestLoop events (finalOutput a.finalEntryState a.lengthWord) ∧
      LinkedReplay b.digestLoop events (finalOutput b.finalEntryState b.lengthWord) ∧ events.length ≤ 96 := by
  let x := ordinaryDigestLoop a
  let y := ordinaryDigestLoop b
  have stack (c : Invocation base) : c.digestLoop.sp = c.view.sp - 400#64 := by
    have reset (s : Arm64.State) : (Crypto.ARM64.Imported.runDecoded digestReset s).sp = s.sp := rfl
    have last := ordinaryLast c
    exact (reset (shortReturned c.lastPad)).trans (last.compression.result.stack.trans last.inputs.stack)
  have sameStack := (stack a).trans ((congrArg (· - 400#64) sp).trans (stack b).symm)
  have sameCtx := x.context.trans ((congrArg (· - 304#64) sp).trans y.context.symm)
  have sameOut := x.output.trans (output.trans y.output.symm)
  obtain ⟨events, p, q⟩ := digest_public x.grants y.grants x.pc y.pc x.text y.text x.live y.live sameStack sameCtx sameOut
  have forms : (Crypto.SHA512Block.ARM64.digestLoopCode 8).all Crypto.Poly1305.ARM64.localInstruction = true :=
    by decide +kernel
  refine ⟨events, LinkedReplay.from p (linkLocal forms), LinkedReplay.from q (linkLocal forms), ?_⟩
  rw [p.event_count]
  decide +kernel

end Crypto.SHA512Blocks.ARM64.Caller
