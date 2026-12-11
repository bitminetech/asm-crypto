import Proofs.SHA512Update.ARM64PublicPaths

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (linkLocal publicArgs_trace OrdinaryABI)
open Crypto.SHA512OneShot.ARM64 (copyBuffer_data copyPrefix_effect copyPrefix seedCopyCode CopyGrants)
open Crypto.SHA512Block.ARM64 (seedCopyTest seedCopyTest_effect)

theorem refill_count_matched {s t} (pub : PublicEntry s t) : refillCount s = refillCount t := by
  unfold refillCount
  rw [pub.length, pub.filled]

structure RefillPublic (s t : Arm64.State) : Prop where
  stack : s.sp = t.sp
  context : s.readReg64 .x19 = t.readReg64 .x19
  source : s.readReg64 .x20 = t.readReg64 .x20
  length : s.readReg64 .x21 = t.readReg64 .x21
  filled : s.readReg64 .x22 = t.readReg64 .x22

theorem described_public {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t) :
    RefillPublic (described s) (described t) := by
  have x := described_replays a.opening a.descriptor
  have y := described_replays b.opening b.descriptor
  exact ⟨x.stack.trans ((congrArg (· - 112#64) pub.stack).trans y.stack.symm),
    x.context.trans (pub.context.trans y.context.symm),
    x.source.trans (pub.source.trans y.source.symm),
    x.remaining.trans (pub.length.trans y.remaining.symm),
    x.fillCount.trans (pub.filled.trans y.fillCount.symm)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem refillSetup_observed (s : Arm64.State) :
    decodedEvents refillSetup s = ([⟨s.pc + 0#64, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 12#64, s.pc + 16#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 16#64, s.pc + 20#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 20#64, s.pc + 24#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 24#64, s.pc + 28#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 28#64, s.pc + 32#64, s.sp, s.sp, []⟩] :
      List InstructionObservation) := by
  simp (config := {decide := true}) [decodedEvents, refillSetup, Crypto.ARM64.Imported.instructionObservation,
    Crypto.ARM64.Imported.dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execAddSubShift,
    Arm64.execMoveWide, Arm64.execCondSelect, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPState, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, BitVec.add_assoc]

theorem refill_matched {base s t n} (pub : RefillPublic s t)
    (ps : s.pc = base + 64#64) (pt : t.pc = base + 64#64)
    (ls : s.status = .Running) (lt : t.status = .Running)
    (cs : (program base).CodeLoaded s.mem) (ct : (program base).CodeLoaded t.mem)
    (a : CopyGrants (refillStarted s) n) (b : CopyGrants (refillStarted t) n) :
    ∃ events, LinkedReplay s events (refillRouted s n) ∧ LinkedReplay t events (refillRouted t n) ∧
      (refillRouted s n).pc = (refillRouted t n).pc ∧ events.length ≤ 5 * n + 12 := by
  have x := refill_effect s
  have y := refill_effect t
  have liveS := x.status.trans ls
  have liveT := y.status.trans lt
  obtain ⟨_, argsS⟩ := fragment_replay refill_checked ps cs liveS
  obtain ⟨_, argsT⟩ := fragment_replay refill_checked pt ct liveT
  have eq : decodedEvents refillSetup s = decodedEvents refillSetup t := by
    rw [refillSetup_observed, refillSetup_observed, ps, pt, pub.stack]
  have basic := linkLocal (checkStraightLine_permitted refill_checked)
  have one := LinkedReplay.from argsS basic
  have two := (argsS.decoded_events.trans (eq.trans argsT.decoded_events.symm)).symm ▸ LinkedReplay.from argsT basic
  have stack := x.stack.trans (pub.stack.trans y.stack.symm)
  have start (u : Arm64.State) (p : u.pc = base + 64#64) : (refillStarted u).pc = base + 96#64 := by
    rw [show (refillStarted u).pc = _ from (refill_effect u).cursor, p, BitVec.add_assoc]
    rfl
  obtain ⟨_, ss, ts⟩ := refill_copy_matched a b (start s ps) (start t pt) (one.keepsCode cs) (two.keepsCode ct)
    liveS liveT stack (x.source.trans (pub.source.trans y.source.symm))
    (x.dest.trans ((congrArg₂ (fun q v : Word => q + 72#64 + v) pub.context pub.filled).trans y.dest.symm))
  have forms : (seedCopyCode n ++ seedCopyTest).all localInstruction = true := by
    simp only [List.all_append, Crypto.SHA512OneShot.ARM64.seedCopyCode_local, Bool.true_and]
    decide +kernel
  have left := one.append (LinkedReplay.from ss (linkLocal forms))
  have right := two.append (LinkedReplay.from ts (linkLocal forms))
  have copied (u : Arm64.State) (g : CopyGrants (refillStarted u) n) (p : u.pc = base + 64#64)
      (l : u.status = .Running) :
      (refillCopied u n).pc = base + 116#64 ∧ (refillCopied u n).status = .Running := by
    refine ⟨?_, ?_⟩
    · rw [show (refillCopied u n).pc = _ from (copyBuffer_data (refillStarted u) n g).1,
        start u p, BitVec.add_assoc]
      rfl
    · exact (seedCopyTest_effect _).status.trans
        ((copyPrefix_effect _ _ g _ (Nat.le_refl n)).status.trans ((refill_effect u).status.trans l))
  obtain ⟨atS, activeS⟩ := copied s a ps ls
  obtain ⟨atT, activeT⟩ := copied t b pt lt
  have gateS := refill_gate_effect (refillCopied s n)
  have gateT := refill_gate_effect (refillCopied t n)
  have viewS := refill_view s n a
  have viewT := refill_view t n b
  have fillEq : (refillRouted s n).readReg64 .x22 = (refillRouted t n).readReg64 .x22 :=
    viewS.filled.trans ((congrArg (· + BitVec.ofNat 64 n) pub.filled).trans viewT.filled.symm)
  have filled (u : Arm64.State) :
      (refillRouted u n).readReg64 .x22 = (refillCopied u n).readReg64 .x22 := by
    unfold Arm64.State.readReg64
    have g := refill_gate_effect (refillCopied u n)
    rw [show (refillRouted u n).regs = _ from g.2.1, show (refillRouted u n).sp = _ from g.2.2.1]
  have samePC : (refillRouted s n).pc = (refillRouted t n).pc := by
    rw [show (refillRouted s n).pc = _ from gateS.1, show (refillRouted t n).pc = _ from gateT.1, atS, atT,
      ← filled s, ← filled t, fillEq]
  have sameSP : (refillCopied s n).sp = (refillCopied t n).sp :=
    gateS.2.2.1.symm.trans (viewS.stack.trans (pub.stack.trans (gateT.2.2.1.symm.trans viewT.stack).symm))
  obtain ⟨_, gs⟩ := fragment_replay refill_gate_checked atS (left.keepsCode cs) (gateS.2.2.2.2.trans activeS)
  obtain ⟨_, gt⟩ := fragment_replay refill_gate_checked atT (right.keepsCode ct) (gateT.2.2.2.2.trans activeT)
  have same : decodedEvents refillGate (refillCopied s n) = decodedEvents refillGate (refillCopied t n) := by
    rw [refill_observed, refill_observed]
    change branchEvents (refillCopied s n) (refillRouted s n).pc =
      branchEvents (refillCopied t n) (refillRouted t n).pc
    rw [samePC]
    unfold branchEvents
    rw [atS, atT, sameSP]
  have allow := linkLocal (checkStraightLine_permitted refill_gate_checked)
  refine ⟨_, left.append (LinkedReplay.from gs allow), right.append
    ((gs.decoded_events.trans (same.trans gt.decoded_events.symm)).symm ▸ LinkedReplay.from gt allow), samePC, ?_⟩
  simp only [List.length_append, argsS.event_count, ss.event_count, gs.event_count, seedCopyCost]
  have : refillSetup.length + seedCopyTest.length + refillGate.length ≤ 12 := by decide +kernel
  omega

end Crypto.SHA512Update.ARM64
