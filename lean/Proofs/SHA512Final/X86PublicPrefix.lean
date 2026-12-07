import Proofs.SHA512Final.X86Selection
import Proofs.SHA512Final.X86Linked
import Proofs.SHA512Blocks.X86OrdinaryPaddingTrace

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.X86_64 hiding zeroPrefix_effect
open Crypto.SHA512Blocks.X86_64.Caller
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.Ed25519.PublicKey.X86_64 (callerEnter_tracePublic)
open Crypto.SHA512OneShot.X86_64 (ZeroInput)

structure PublicEntry (s t : Cpu) (x y : Input) : Prop where
  count : x.count = y.count
  ctx : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem final_fetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode final base v = routineFetch base .final v := by
  intro v
  exact congrArg (fun p : Val => Crypto.X86_64.FieldReplay.fetch seedDecode final p v) (BitVec.add_zero base).symm

set_option maxRecDepth 8192 in
theorem opening_matched {base a b s t x y} (left : Entry base a s x) (right : Entry base b t y)
    (pub : PublicEntry s t x y) :
    ∃ events, LinkedReplay base a s events (finalMarked s) ∧
      LinkedReplay base b t events (finalMarked t) ∧ events.length ≤ 32 := by
  have ls := opening left
  have rt := opening right
  have saveObs : blockObservation finalSaveCode s = blockObservation finalSaveCode t := by
    rw [ordinaryScalarObs, ordinaryScalarObs]
    exact callerEnter_tracePublic 8 4 (left.pc.trans right.pc.symm) pub.stack left.live right.live
  obtain ⟨_, saveS, saveT, saveN⟩ := matchedFragment (final_fetch base) ls.save rt.save saveObs
  have countS : (finalSaved s).mem.readSize .q ((finalSaved s).regs.get .rdi + 64#64) = x.count :=
    (congrArg (fun p : Val => (finalSaved s).mem.readSize .q (p + 64#64)) ls.savedContext).trans ls.count
  have countT : (finalSaved t).mem.readSize .q ((finalSaved t).regs.get .rdi + 64#64) = y.count :=
    (congrArg (fun p : Val => (finalSaved t).mem.readSize .q (p + 64#64)) rt.savedContext).trans rt.count
  have ctx := ls.savedContext.trans (pub.ctx.trans rt.savedContext.symm)
  have obs : blockObservation finalMarkerCode (finalSaved s) = blockObservation finalMarkerCode (finalSaved t) := by
    rw [marker_observed _ _ ls.savedLive countS, marker_observed _ _ rt.savedLive countT,
      ls.savedPC, rt.savedPC, ctx, pub.count]
  obtain ⟨_, markS, markT, markN⟩ := matchedFragment (final_fetch base) ls.mark rt.mark obs
  refine ⟨_, saveS.append markS, saveT.append markT, ?_⟩
  rw [List.length_append, saveN, markN]
  decide +kernel

set_option maxRecDepth 8192 in
theorem padding_matched {base a b s t x y} (left : Entry base a s x) (right : Entry base b t y)
    (pub : PublicEntry s t x y) :
    ∃ events, LinkedReplay base a (finalMarked s) events (padded s x) ∧
      LinkedReplay base b (finalMarked t) events (padded t y) ∧ events.length ≤ 2064 := by
  have ls := opening left
  have rt := opening right
  have zs := buffer_admitted left
  have zt := buffer_admitted right
  have limit : first x ≤ 128 := by
    have := Nat.mod_lt x.count.toNat (by decide : 0 < 128)
    unfold first
    omega
  have start : first x = first y := congrArg (fun n : Val => n.toNat % 128 + 1) pub.count
  have pS := ls.marker.buffer.trans (congrArg (· + 72#64) ls.savedContext)
  have pT := rt.marker.buffer.trans (congrArg (· + 72#64) rt.savedContext)
  have ptr := pS.trans ((congrArg (· + 72#64) pub.ctx).trans pT.symm)
  have place : ZeroPlacement base b (finalMarked t) (first x) := start.symm ▸ zeroPlacement_fromMemory zt
  have idx : ZeroInput (finalMarked t) (first x) := start.symm ▸ zt.input
  obtain ⟨_, events, runS, runT, bound⟩ := zeroFinished_matched (zeroPlacement_fromMemory zs) place
    zs.input idx (zs.pc.trans zt.pc.symm) limit ptr
  have zeroCount (z : Input) : 128 - first z = paddingCount z.count := by
    unfold first paddingCount
    omega
  have finishS : zeroTested (zeroPrefix (finalMarked s) (128 - first x)) = padded s x :=
    congrArg (fun n => zeroTested (zeroPrefix (finalMarked s) n)) (zeroCount x)
  have finishT : zeroTested (zeroPrefix (finalMarked t) (128 - first x)) = padded t y :=
    congrArg (fun n => zeroTested (zeroPrefix (finalMarked t) n))
      ((congrArg (128 - ·) start).trans (zeroCount y))
  exact ⟨events, finishS ▸ LinkedReplay.fromScalar (final_fetch base) runS,
    finishT ▸ LinkedReplay.fromScalar (final_fetch base) runT, bound⟩

private def chooseEvents (pc context : Val) : List Crypto.X86_64.Event :=
  [(pc, chooseShort[0]!, [⟨false, context + 64#64, 8⟩]), (pc + 4#64, chooseShort[1]!, []),
    (pc + 8#64, chooseShort[2]!, []), (pc + 12#64, chooseShort[3]!, [])]

private theorem choose_observed (s : Cpu) (live : s.ms = none) :
    blockObservation chooseShort s = chooseEvents s.rip (s.regs.get .rbx) := by
  simp [blockObservation, chooseShort, finalOnlyOneBlock, chooseEvents, atBase,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem selection_matched {base a b s t x y} (left : Entry base a s x) (right : Entry base b t y)
    (pub : PublicEntry s t x y) :
    ∃ events, LinkedReplay base a (padded s x) events (selected s x) ∧
      LinkedReplay base b (padded t y) events (selected t y) ∧ events.length = 4 := by
  have ls := selection left
  have rt := selection right
  have ctx := ls.paddedContext.trans (pub.ctx.trans rt.paddedContext.symm)
  have obs : blockObservation chooseShort (padded s x) = blockObservation chooseShort (padded t y) := by
    rw [choose_observed _ ls.paddedLive, choose_observed _ rt.paddedLive, ls.paddedPC, rt.paddedPC, ctx]
  exact matchedFragment (final_fetch base) ls.choose rt.choose obs

end Crypto.SHA512Final.X86_64
