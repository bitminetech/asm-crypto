import Proofs.SHA512Update.X86ScheduledResult

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (updateFetch ordinaryScalarObs
  skipRefill skipBlocks)
open Crypto.Ed25519.PublicKey.X86_64 (callerEnter_tracePublic)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state)

structure PublicEntry (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  context : s.regs.get .rdi = t.regs.get .rdi
  descriptor : s.regs.get .rsi = t.regs.get .rsi
  offset : updateOffsetWord s = updateOffsetWord t
  length : updateLengthWord s = updateLengthWord t
  fill : updateCountWord s &&& 127#64 = updateCountWord t &&& 127#64
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem PublicEntry.source {s t} (pub : PublicEntry s t) :
    s.regs.get .rsi + updateOffsetWord s = t.regs.get .rsi + updateOffsetWord t :=
  congrArg₂ (· + ·) pub.descriptor pub.offset

theorem PublicEntry.refillLength {s t} (pub : PublicEntry s t) : refillCount s = refillCount t := by
  simp only [refillCount, fillCount, pub.length, pub.fill]

private theorem refillObserved {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) :
    blockObservation skipRefill s = blockObservation skipRefill t := by
  simp (config := {decide := true}) [skipRefill, updateNoPartialCode, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, liveS, liveT, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.setRip, Cpu.setFlags, pc]

theorem gateObserved {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) :
    blockObservation skipBlocks s = blockObservation skipBlocks t := by
  simp (config := {decide := true}) [skipBlocks, updateNoBlocksCode, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, liveS, liveT, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg, Flags.shiftCount, pc]

private theorem saved_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pub : PublicEntry s t) (pc : s.rip = t.rip) :
    let u := updateSaved s
    let v := updateSaved t
    u.ms = none ∧ v.ms = none ∧ u.rip = v.rip ∧ u.regs.get .rdi = v.regs.get .rdi ∧
      u.regs.get .rsi = v.regs.get .rsi := by
  rw [show updateSaved s = enteredCaller s 8#64 4 from caller_enter_execution s 8#64 4 ls,
    show updateSaved t = enteredCaller t 8#64 4 from caller_enter_execution t 8#64 4 lt]
  have one := entered_caller_state s 8#64 4
  have two := entered_caller_state t 8#64 4
  refine ⟨one.1.trans ls, two.1.trans lt,
    one.2.1.trans ((congrArg (· + (10#64 + BitVec.ofNat 64 4)) pc).trans two.2.1.symm), ?_, ?_⟩
  · rw [one.2.2.1, two.2.2.1, Regs.get_set_ne _ _ _ _ (by decide),
      Regs.get_set_ne _ _ _ _ (by decide), pub.context]
  · rw [one.2.2.1, two.2.2.1, Regs.get_set_ne _ _ _ _ (by decide),
      Regs.get_set_ne _ _ _ _ (by decide), pub.descriptor]

theorem prefix_matched {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t) :
    ∃ events, UpdateReplay root a s events (afterSkip s) ∧ UpdateReplay root b t events (afterSkip t) ∧
      events.length ≤ 32 := by
  have one := left.opening
  have two := right.opening
  have pc := one.pc.trans two.pc.symm
  have obs : blockObservation updateSaveCode s = blockObservation updateSaveCode t := by
    rw [ordinaryScalarObs, ordinaryScalarObs]
    exact callerEnter_tracePublic 8 4 pc pub.stack one.live two.live
  obtain ⟨_, saveS, saveT, saveCost⟩ := matchedFragment (updateFetch root) one.save two.save obs
  obtain ⟨ls, lt, pc', ctx, input⟩ := saved_public one.live two.live pub pc
  obtain ⟨_, descS, descT, descCost⟩ := matchedFragment (updateFetch root) one.descriptor two.descriptor
    (updateDescriptor_observedMatch ls lt pc' ctx input)
  have ds := (described_replays one).2
  have dt := (described_replays two).2
  obtain ⟨_, skipS, skipT, skipCost⟩ := matchedFragment (updateFetch root) left.skip_refill.1 right.skip_refill.1
    (refillObserved ds.live dt.live (ds.pc.trans dt.pc.symm))
  refine ⟨_, (saveS.append descS).append skipS, (saveT.append descT).append skipT, ?_⟩
  simp only [List.length_append, saveCost, descCost, skipCost]
  decide +kernel

theorem fresh_prefix_matched {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t)
    (emptyS : updateCountWord s &&& 127#64 = 0#64) (emptyT : updateCountWord t &&& 127#64 = 0#64) :
    ∃ events, UpdateReplay root a s events (afterGate s) ∧ UpdateReplay root b t events (afterGate t) ∧
      events.length ≤ 36 := by
  obtain ⟨_, ps, pt, prefixCost⟩ := prefix_matched left right pub
  obtain ⟨_, pcS, liveS, _⟩ := left.skip_refill
  obtain ⟨_, pcT, liveT, _⟩ := right.skip_refill
  rw [if_pos emptyS] at pcS
  rw [if_pos emptyT] at pcT
  obtain ⟨_, gs, gt, gateCost⟩ := matchedFragment (updateFetch root)
    (left.fresh_gate emptyS).gate (right.fresh_gate emptyT).gate
    (gateObserved liveS liveT (pcS.trans pcT.symm))
  refine ⟨_, ps.append gs, pt.append gt, ?_⟩
  have limit : skipBlocks.length ≤ 4 := by decide +kernel
  simp only [List.length_append, gateCost]
  omega

end Crypto.SHA512Update.X86_64
