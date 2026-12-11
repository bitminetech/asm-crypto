import Proofs.SHA512OneShot.ARM64BlockInputCursor
import Proofs.SHA512Block.ARM64CompressionTrace
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses
  addWithCarry64_sub)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.SHA512Block.ARM64
open Crypto.Reference.SHA512Block (Word Block)

private def latchEvents (pc sp : Word) (remaining : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + (if remaining = 0#64 then 8#64 else -900#64), sp, sp, []⟩]

private theorem latch_observed (s : Arm64.State) (remaining : BitVec 64)
    (count : s.readReg64 .x2 = remaining + 1#64) :
    decodedEvents blockLatch s = latchEvents s.pc s.sp remaining := by
  have raw : s.regs.regs 2#5 = remaining + 1#64 := count
  have result := addWithCarry64_sub (remaining + 1#64) 1#64
  have complement : (~~~1#64) = 18446744073709551614#64 := rfl
  rw [complement, BitVec.add_sub_cancel] at result
  have taken : Arm64.ConditionHolds .NE
      (Arm64.AddWithCarry64 (remaining + 1#64) 18446744073709551614#64 true).2 =
        (remaining != 0#64) := by
    change Bool.not ((Arm64.AddWithCarry64 (remaining + 1#64) 18446744073709551614#64 true).1 == 0#64) =
      Bool.not (remaining == 0#64)
    rw [result]
  by_cases empty : remaining = 0#64 <;>
    simp (config := {decide := true}) [decodedEvents, blockLatch, blockReturn, latchEvents,
      instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC,
      Arm64.State.readReg64, Arm64.State.setPState, Arm64.State.writeReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.State.setPC, raw, result, taken, empty, BitVec.add_assoc]

private def setupEvents (pc sp : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩]

private theorem setup_observed (s : Arm64.State) :
    decodedEvents blockSetup s = setupEvents s.pc s.sp := by
  simp (config := {decide := true}) [decodedEvents, blockSetup, blockEntry, setupEvents,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.execMoveWide, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.write, BitVec.add_assoc]

private theorem compressorBody_local : compressorTraceCode.all Crypto.Poly1305.ARM64.localInstruction = true := by
  have count : scheduleCount.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  have prepare : roundSetup.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  simp [compressorTraceCode, loadInputCode_local, scheduleLoopCode_local, allRoundGroupsCode_good,
    feedCode_local 4 (by decide), count, prepare]

structure BlockPublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  source : s.readReg64 .x1 = t.readReg64 .x1
  hash : hashAddress s = hashAddress t

set_option maxRecDepth 8192 in
theorem runBlock_tracePublic {base : Word} {s t : Arm64.State} (left right : Block)
    (a : BlockOperand s left) (b : BlockOperand t right)
    (pcS : s.pc = base + 12#64) (pcT : t.pc = base + 12#64)
    (textS : (blockProgram base).CodeLoaded s.mem) (textT : (blockProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (same : BlockPublic s t) (remaining : BitVec 64)
    (countS : s.readReg64 .x2 = remaining + 1#64) (countT : t.readReg64 .x2 = remaining + 1#64) :
    ∃ events,
      Replay (blockProgram base) s (blockSetup ++ compressorTraceCode ++ blockLatch) events (runBlock s) ∧
      Replay (blockProgram base) t (blockSetup ++ compressorTraceCode ++ blockLatch) events (runBlock t) ∧
      BlockPublic (runBlock s) (runBlock t) ∧
      (runBlock s).pc = base + (if remaining = 0#64 then 920#64 else 12#64) ∧
      (blockProgram base).CodeLoaded (runBlock s).mem ∧ (blockProgram base).CodeLoaded (runBlock t).mem := by
  let setupS := runDecoded blockSetup s
  let setupT := runDecoded blockSetup t
  let digestS := compressorDigest setupS
  let digestT := compressorDigest setupT
  have setupCheck : checkStraightLine blockProgram 12 blockSetup = true := by decide +kernel
  have latchCheck : checkStraightLine blockProgram 912 blockLatch = true := by decide +kernel
  have setupFacts (u : Arm64.State) :
      let prepared := runDecoded blockSetup u
      prepared.pc = u.pc + 8#64 ∧ prepared.status = u.status ∧ prepared.sp = u.sp ∧
      prepared.readReg64 .x1 = u.readReg64 .x1 ∧ hashAddress prepared = hashAddress u ∧
      prepared.readReg64 .x2 = u.readReg64 .x2 := by
    rw [blockSetup_effect]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have initS := setupFacts s
  have initT := setupFacts t
  obtain ⟨_, beginS⟩ := fragment_replay setupCheck pcS textS (initS.2.1.trans liveS)
  obtain ⟨_, beginT⟩ := fragment_replay setupCheck pcT textT (initT.2.1.trans liveT)
  have beginMatch : decodedEvents blockSetup s = decodedEvents blockSetup t := by
    rw [setup_observed, setup_observed, same.pc, same.stack]
  have tableS := beginS.keeps_code (checkStraightLine_permitted setupCheck) textS
  have tableT := beginT.keeps_code (checkStraightLine_permitted setupCheck) textT
  have placeS : setupS.pc = base + 20#64 := by
    rw [show setupS.pc = _ from initS.1, pcS, BitVec.add_assoc]
    rfl
  have placeT : setupT.pc = base + 20#64 := by
    rw [show setupT.pc = _ from initT.1, pcT, BitVec.add_assoc]
    rfl
  obtain ⟨_, coreS, coreT⟩ := compressor_tracePublic a.compressor b.compressor placeS placeT tableS tableT
    beginS.done_running beginT.done_running
    (initS.2.2.1.trans (same.stack.trans initT.2.2.1.symm))
    (initS.2.2.2.1.trans (same.source.trans initT.2.2.2.1.symm))
    (initS.2.2.2.2.1.trans (same.hash.trans initT.2.2.2.2.1.symm))
  have progressS := compressorDigest_control setupS a.compressor
  have progressT := compressorDigest_control setupT b.compressor
  have posS : digestS.pc = base + 912#64 := by
    rw [show digestS.pc = _ from progressS.pc, placeS, BitVec.add_assoc]
    rfl
  have posT : digestT.pc = base + 912#64 := by
    rw [show digestT.pc = _ from progressT.pc, placeT, BitVec.add_assoc]
    rfl
  have nS := progressS.blocks.trans (initS.2.2.2.2.2.trans countS)
  have nT := progressT.blocks.trans (initT.2.2.2.2.2.trans countT)
  have latchS := blockLatch_effect digestS remaining nS
  have latchT := blockLatch_effect digestT remaining nT
  have latchTextS := coreS.keeps_code compressorBody_local tableS
  have latchTextT := coreT.keeps_code compressorBody_local tableT
  obtain ⟨_, endS⟩ := fragment_replay latchCheck posS latchTextS (latchS.status.trans coreS.done_running)
  obtain ⟨_, endT⟩ := fragment_replay latchCheck posT latchTextT (latchT.status.trans coreT.done_running)
  have sharedSP : digestS.sp = digestT.sp := progressS.stack.trans
    (initS.2.2.1.trans (same.stack.trans (initT.2.2.1.symm.trans progressT.stack.symm)))
  have endMatch : decodedEvents blockLatch digestS = decodedEvents blockLatch digestT := by
    rw [latch_observed _ _ nS, latch_observed _ _ nT, posS, posT, sharedSP]
  have exit : (runBlock s).pc = base + (if remaining = 0#64 then 920#64 else 12#64) := by
    rw [show (runBlock s).pc = _ from latchS.cursor, posS]
    split <;> rw [BitVec.add_assoc] <;> rfl
  have samePC : (runBlock s).pc = (runBlock t).pc := by
    rw [show (runBlock s).pc = _ from latchS.cursor, show (runBlock t).pc = _ from latchT.cursor, posS, posT]
  have source (u : Arm64.State) (block : Block) (ready : BlockOperand u block) :
      (runBlock u).readReg64 .x1 = u.readReg64 .x1 + 128#64 := by
    have tail := decoded_register_frame (fun r => r == 1) blockLatch
      (compressorDigest (runDecoded blockSetup u)) (by decide +kernel)
    exact (tail.regs 1 (by decide)).trans ((body_advances_input _ ready.compressor).trans
      (congrArg (· + 128#64) (setupFacts u).2.2.2.1))
  rw [beginS.decoded_events] at beginS
  rw [beginT.decoded_events, ← beginMatch] at beginT
  rw [endS.decoded_events] at endS
  rw [endT.decoded_events, ← endMatch] at endT
  exact ⟨_, (beginS.append coreS).append endS, (beginT.append coreT).append endT,
    ⟨samePC, latchS.stack.trans (sharedSP.trans latchT.stack.symm),
      (source s left a).trans ((congrArg (· + 128#64) same.source).trans (source t right b).symm),
      latchS.hash.trans (progressS.context.trans (initS.2.2.2.2.1.trans
        (same.hash.trans (initT.2.2.2.2.1.symm.trans (progressT.context.symm.trans latchT.hash.symm)))))⟩,
    exit, endS.keeps_code (checkStraightLine_permitted latchCheck) latchTextS,
    endT.keeps_code (checkStraightLine_permitted latchCheck) latchTextT⟩

def blockTraceLength : Nat :=
  (blockSetup ++ compressorTraceCode ++ blockLatch).length

set_option maxRecDepth 8192 in
theorem runBlocks_tracePublic {base : Word} {s t : Arm64.State} (left right : List Block)
    (lengths : left.length = right.length) (fit : left.length < 2 ^ 64)
    (a : LoopInputs left s) (b : LoopInputs right t)
    (pcS : left ≠ [] → s.pc = base + 12#64) (pcT : right ≠ [] → t.pc = base + 12#64)
    (textS : (blockProgram base).CodeLoaded s.mem) (textT : (blockProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (same : BlockPublic s t)
    (countS : s.readReg64 .x2 = BitVec.ofNat 64 left.length)
    (countT : t.readReg64 .x2 = BitVec.ofNat 64 right.length) :
    ∃ code events,
      Replay (blockProgram base) s code events (runBlocks left.length s) ∧
      Replay (blockProgram base) t code events (runBlocks right.length t) ∧
      BlockPublic (runBlocks left.length s) (runBlocks right.length t) ∧
      (left ≠ [] → (runBlocks left.length s).pc = base + 920#64) ∧
      (blockProgram base).CodeLoaded (runBlocks left.length s).mem ∧
      (blockProgram base).CodeLoaded (runBlocks right.length t).mem ∧
      code.all Crypto.Poly1305.ARM64.localInstruction = true ∧ events.length ≤ 16000 * left.length ∧ events.length = blockTraceLength * left.length := by
  induction left generalizing right s t with
  | nil =>
    have empty : right = [] := List.length_eq_zero_iff.mp lengths.symm
    subst right
    exact ⟨[], [], .nil _ liveS, .nil _ liveT, same, fun impossible => False.elim (impossible rfl),
      textS, textT, rfl, by simp, by simp⟩
  | cons l left ih =>
    cases right with
    | nil => simp at lengths
    | cons r right =>
      have lengths' : left.length = right.length := by simpa using lengths
      have fit' : left.length < 2 ^ 64 := by
        have hold : left.length + 1 < 2 ^ 64 := fit
        omega
      have counterS : s.readReg64 .x2 = BitVec.ofNat 64 left.length + 1#64 := by
        simpa only [List.length_cons, BitVec.ofNat_add] using countS
      have counterT : t.readReg64 .x2 = BitVec.ofNat 64 left.length + 1#64 := by
        simpa only [List.length_cons, BitVec.ofNat_add, lengths'.symm] using countT
      obtain ⟨headA, tailA⟩ := a
      obtain ⟨headB, tailB⟩ := b
      let rem := BitVec.ofNat 64 left.length
      obtain ⟨_, oneS, oneT, next, pc, codeS, codeT⟩ := runBlock_tracePublic l r headA headB
        (pcS (by simp)) (pcT (by simp)) textS textT liveS liveT same rem counterS counterT
      have more : left ≠ [] → rem ≠ 0#64 := by
        intro nonempty zero
        have number := congrArg BitVec.toNat zero
        change left.length % 2 ^ 64 = 0 at number
        rw [Nat.mod_eq_of_lt fit'] at number
        exact nonempty (List.length_eq_zero_iff.mp number)
      have nextPC (h : left ≠ []) : (runBlock s).pc = base + 12#64 := by
        rwa [if_neg (more h)] at pc
      have nextPCT (h : right ≠ []) : (runBlock t).pc = base + 12#64 := by
        rw [← next.pc]
        apply nextPC
        intro empty
        have zero : left.length = 0 := by simp [empty]
        exact h (List.length_eq_zero_iff.mp (lengths'.symm.trans zero))
      have countNextS := (runBlock_hash s l headA rem counterS).2
      have countNextT : (runBlock t).readReg64 .x2 = BitVec.ofNat 64 right.length := by
        rw [← lengths']
        exact (runBlock_hash t r headB rem counterT).2
      obtain ⟨_, _, restS, restT, done, out, finalS, finalT, forms, cost, exactCost⟩ := ih right lengths' fit' tailA tailB nextPC nextPCT
        codeS codeT oneS.done_running oneT.done_running next countNextS countNextT
      have exit : (runBlocks left.length (runBlock s)).pc = base + 920#64 := by
        by_cases empty : left = []
        · subst left
          exact pc
        · exact out empty
      refine ⟨_, _, oneS.append restS, oneT.append restT, done, fun _ => exit, finalS, finalT, ?_, ?_, ?_⟩
      · have valid : (blockSetup ++ compressorTraceCode ++ blockLatch).all Crypto.Poly1305.ARM64.localInstruction = true := by
          decide +kernel
        simpa only [List.all_append, valid, Bool.true_and] using forms
      · rw [List.length_append, oneS.event_count, List.length_cons]
        have short : (blockSetup ++ compressorTraceCode ++ blockLatch).length ≤ 16000 := by decide +kernel
        omega
      · rw [List.length_append, oneS.event_count, List.length_cons, Nat.mul_succ, exactCost, blockTraceLength]
        exact Nat.add_comm _ _

end Crypto.SHA512OneShot.ARM64
