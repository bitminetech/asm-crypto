import Proofs.SHA512Final.X86PublicCompress

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller
open Crypto.SHA512Blocks.X86_64 (returned)
open Crypto.SHA512OneShot.X86_64 (clearIndex clearWordBody clearBranch clearWord clearPrefix clearPrefix_effect)

private def clearEvents (pc buffer index : Val) : List Crypto.X86_64.Event :=
  [(pc, clearWord[0]!, [⟨true, buffer + index, 8⟩]), (pc + 8#64, clearWord[1]!, []),
    (pc + 12#64, clearWord[2]!, []), (pc + 16#64, clearWord[3]!, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem clear_observed (s : Cpu) (live : s.ms = none) :
    blockObservation clearWord s = clearEvents s.rip (s.regs.get .r12) (s.regs.get .rcx) := by
  simp (config := {decide := true}) [blockObservation, clearWord, clearWordBody, clearBranch, clearEvents, bufferIndex,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, Scale.toVal, BitVec.add_assoc]


private structure ClearPublic (base : Val) (s : Cpu) (buffer : Val) : Prop where
  pc : s.rip = base + 97#64
  live : s.ms = none
  index : s.regs.get .rcx = 0#64
  bufferEq : s.regs.get .r12 = buffer
  canonicalPC : canonical s.rip = true

set_option maxRecDepth 16384 in
private theorem clearCyclesMatched {base a b s t bufferS bufferT}
    (left : ClearPublic base s bufferS) (right : ClearPublic base t bufferT)
    (buffer : bufferS = bufferT) (n : Nat) (fit : n ≤ 14)
    (permitS : ∀ i < 14, RepairedFinalAccess base a (clearPrefix s i) clearWord)
    (permitT : ∀ i < 14, RepairedFinalAccess base b (clearPrefix t i) clearWord) :
    ∃ events, LinkedReplay base a s events (clearPrefix s n) ∧
      LinkedReplay base b t events (clearPrefix t n) ∧ events.length = 4 * n := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, rfl⟩
  | succ n ih =>
    obtain ⟨_, p, q, count⟩ := ih (by omega)
    have u := clearPrefix_effect s left.index left.live left.canonicalPC n (by omega)
    have v := clearPrefix_effect t right.index right.live right.canonicalPC n (by omega)
    have observed : blockObservation clearWord (clearPrefix s n) = blockObservation clearWord (clearPrefix t n) := by
      rw [clear_observed _ u.live, clear_observed _ v.live, u.cursor, v.cursor, left.pc, right.pc,
        u.regs .r12 (by decide), v.regs .r12 (by decide), left.bufferEq, right.bufferEq, buffer, u.index, v.index]
    obtain ⟨_, p', q', next⟩ := matchedFragment (final_fetch base)
      (permitS n (by omega)) (permitT n (by omega)) observed
    exact ⟨_, p.append p', q.append q', by rw [List.length_append, count, next]; rfl⟩

private theorem reset_observed {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = t.rip) :
    blockObservation [clearIndex] s = blockObservation [clearIndex] t := by
  simp [blockObservation, clearIndex, pc, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

set_option maxRecDepth 16384 in
private theorem clearResetPublic (base : Val) (back : Cpu) (startAddr : Val)
    (live : back.ms = none) (cursor : back.rip = base + 95#64)
    (buffer : back.regs.get .r12 = startAddr) (canonicalLoop : canonical (base + 97#64) = true) :
    ClearPublic base (run [clearIndex] back) startAddr := by
  have reset := resetIndex back live
  have pc : (run [clearIndex] back).rip = base + 97#64 :=
    reset.2.1.trans ((congrArg (· + 2#64) cursor).trans (BitVec.add_assoc _ _ _))
  have target : (run [clearIndex] back).regs.get .r12 = startAddr :=
    (congrArg (fun r : Regs => r.get .r12) reset.1).trans ((Regs.get_set_ne _ _ _ _ (by decide)).trans buffer)
  exact ⟨pc, reset.2.2.1, (congrArg (·.get .rcx) reset.1).trans (Regs.get_set_same _ _ _),
    target, (congrArg canonical pc).trans canonicalLoop⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem extra_matched {base s t x y a b}
    (left : ReturnEntry base a s x) (right : ReturnEntry base b t y)
    (rightsS : BlocksAuthority base a s) (rightsT : BlocksAuthority base b t)
    (pub : PublicEntry s t x y)
    (ls : 112 ≤ x.count.toNat % 128) (lt : 112 ≤ y.count.toNat % 128) :
    ∃ events, LinkedReplay base a (selected s x) events (clearAfterExtra s x) ∧
      LinkedReplay base b (selected t y) events (clearAfterExtra t y) ∧ events.length ≤ 10157 := by
  let us := selected s x
  let ut := selected t y
  have stageS := selection left.toEntry
  have stageT := selection right.toEntry
  have extraS := extra_block left.toBorrowEntry ls
  have extraT := extra_block right.toBorrowEntry lt
  have pcS : us.rip = base + 73#64 := stageS.cursor.trans
    (congrArg (base + ·) (if_neg (Nat.not_lt.mpr ls)))
  have pcT : ut.rip = base + 73#64 := stageT.cursor.trans
    (congrArg (base + ·) (if_neg (Nat.not_lt.mpr lt)))
  have sp := stageS.stack.trans ((congrArg (fun p : Val => p - 56#64) pub.stack).trans stageT.stack.symm)
  obtain ⟨_, digestS, digestT, nDigest⟩ := digest_call_matched left right rightsS rightsT pub stageS.live stageT.live
    (pcS.trans pcT.symm) sp extraS.placed extraT.placed extraS.borrow extraT.borrow
  have outS := extra_return left.toBorrowEntry ls
  have outT := extra_return right.toBorrowEntry lt
  have clearS := clearResetPublic base _ _ outS.live outS.pc outS.buffer (left.code.code 97 (by decide +kernel)).1
  have clearT := clearResetPublic base _ _ outT.live outT.pc outT.buffer (right.code.code 97 (by decide +kernel)).1
  have closedS := clear_extra left.toBorrowEntry ls
  have closedT := clear_extra right.toBorrowEntry lt
  obtain ⟨_, resetS, resetT, nReset⟩ := matchedFragment (final_fetch base) closedS.reset closedT.reset
    (reset_observed outS.live outT.live (outS.pc.trans outT.pc.symm))
  obtain ⟨_, copyS, copyT, nCopy⟩ := clearCyclesMatched clearS clearT
    (congrArg (· + 72#64) pub.ctx) 14 (by decide) closedS.permit closedT.permit
  refine ⟨_, (digestS.append resetS).append copyS, (digestT.append resetT).append copyT, ?_⟩
  simp only [List.length_append, nReset, nCopy, List.length_cons, List.length_nil]
  omega

end Crypto.SHA512Final.X86_64
