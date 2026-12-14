import Proofs.BlsFp12Frobenius.X86PublicCopy
import Proofs.BlsFp12Frobenius.X86ProductStage

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

structure SamePublic (s t : Cpu) : Prop where
  source : input s = input t
  result : output s = output t
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem SamePublic.temp {s t : Cpu} (h : SamePublic s t) : scratch s = scratch t := by
  simp only [scratch, h.stack]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem prepare_public {base : Val} (c d : Invocation base) (same : SamePublic c.cpu d.cpu)
    {s t u v : Cpu} (i : Fin 6) (a : ReadyLane base c.cpu s i) (b : ReadyLane base d.cpu t i)
    {events other : List Event} (one : PrepareTrace base c s u i events) (two : PrepareTrace base d t v i other) :
    events = other := by
  obtain ⟨negLeft, replayLeft, rfl⟩ := one.replay
  obtain ⟨negRight, replayRight, rfl⟩ := two.replay
  have borrowed : BlsFpNeg.X86_64.Standard.ActualRules.EntryPublic (negateCalled base s) (negateCalled base t) := by
    constructor
    · rw [one.negation.pc, two.negation.pc]
    · simp only [BlsFpNeg.X86_64.inputAddr, one.negation.src, two.negation.src, same.source]
    · simp only [BlsFpNeg.X86_64.resultAddr, one.negation.dst, two.negation.dst, same.temp]
    · simp only [BlsFpNeg.X86_64.stackAddr, one.negation.stack, two.negation.stack, same.temp]
  have child := BlsFpNeg.X86_64.Standard.ActualRules.entry_public replayLeft replayRight one.negation.live two.negation.live borrowed one.negation.pc
  have indexed1 := addressing_public i a.pointers a.pc a.live one.located.live
  have indexed2 := addressing_public i b.pointers b.pc b.live two.located.live
  have copied1 := observed_copy _ one.located.live one.outputFit one.inputFit one.copyApart 6 (by decide)
  have copied2 := observed_copy _ two.located.live two.outputFit two.inputFit two.copyApart 6 (by decide)
  change observeOps copy (addressedState s) = _ at copied1
  change observeOps copy (addressedState t) = _ at copied2
  have neg1 := negate_pure (lowCopied s) (show (negatePrepared s).ms = none from one.negation.live)
  have neg2 := negate_pure (lowCopied t) (show (negatePrepared t).ms = none from two.negation.live)
  rw [indexed1, indexed2, copied1, copied2, neg1, neg2, child]
  simp only [src, dst, one.located.copyFrom, two.located.copyFrom, one.located.copyTo, two.located.copyTo,
    one.located.pc, two.located.pc, one.copyPc, two.copyPc, one.prepPc, two.prepPc, one.prepSp, two.prepSp,
    same.source, same.temp, Callee.event]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem product_public {base : Val} (c d : Invocation base) (same : SamePublic c.cpu d.cpu)
    {s t : Cpu} (i : Fin 6) {events other : List Event}
    (one : ProductTrace base c s i events) (two : ProductTrace base d t i other)
    (pcS : s.rip = base + 159#64) (pcT : t.rip = base + 159#64) :
    events = other := by
  obtain ⟨mulLeft, replayLeft, rfl⟩ := one.replay
  obtain ⟨mulRight, replayRight, rfl⟩ := two.replay
  have borrowed : BlsFp2MulStandard.X86_64.SamePublic (multiplyCalled base s) (multiplyCalled base t) := by
    constructor
    · rw [one.applied.pc, two.applied.pc]
    · rw [one.applied.stack, two.applied.stack, same.temp]
    · rw [one.applied.dst, two.applied.dst, same.result]
    · rw [one.applied.factor, two.applied.factor]
    · rw [one.applied.src, two.applied.src, same.temp]
    · exact one.link.trans two.link.symm
  have child := BlsFp2MulStandard.X86_64.public_trace (BlsFp2MulStandard.X86_64.clipped (multiply_inputs c i one.applied))
    (BlsFp2MulStandard.X86_64.clipped (multiply_inputs d i two.applied)) borrowed replayLeft replayRight
  have mul1 := multiply_pure s (show (multiplyPrepared s).ms = none from one.applied.live)
  have mul2 := multiply_pure t (show (multiplyPrepared t).ms = none from two.applied.live)
  rw [mul1, mul2, child, pcS, pcT]
  simp only [Callee.event, one.prepPc, two.prepPc, one.prepSp, two.prepSp, same.temp]

end Crypto.BlsFp12Frobenius.X86_64
