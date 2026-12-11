import Proofs.SHA512Update.ARM64Refill
import Proofs.SHA512Blocks.ARM64UpdateDispatch
import Proofs.SHA512Blocks.ARM64OrdinaryUpdateBlocksTrace

namespace Crypto.SHA512Update.ARM64
set_option maxRecDepth 8192
set_option maxHeartbeats 7500000

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.SHA512Blocks.ARM64.Caller (update update_calls updateOffset staticCount branch_effect checked_branch)

inductive BufferSite where
  | refill
  | unaligned

def BufferSite.offset : BufferSite → Nat
  | .refill => 124
  | .unaligned => 276

def BufferSite.delta : BufferSite → Word
  | .refill => 408#64
  | .unaligned => 256#64

def BufferSite.args (site : BufferSite) : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0,
    .addSubImm .W64 .ADD .x1 .x19 72#12 false,
    staticCount (updateOffset + (site.offset + 8))]

def BufferSite.enter (site : BufferSite) (s : Arm64.State) :=
  runDecoded [.bl site.delta] (runDecoded site.args s)

theorem BufferSite.args_checked (site : BufferSite) :
    checkStraightLine update site.offset site.args = true := by cases site <;> decide +kernel

structure BufferEntry (site : BufferSite) (base : Word) (s t : Arm64.State) : Prop where
  target : t.pc = base + 544#64
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 16)
  stack : t.sp = s.sp
  status : t.status = s.status
  memory : t.mem = s.mem
  context : t.readReg64 .x0 = s.readReg64 .x19
  data : t.readReg64 .x1 = s.readReg64 .x19 + 72#64
  count : t.readReg64 .x2 = base + 2184#64

private theorem args_effect (site : BufferSite) (s : Arm64.State) :
    let t := runDecoded site.args s
    t.pc = s.pc + 12#64 ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.readReg64 .x0 = s.readReg64 .x19 ∧ t.readReg64 .x1 = s.readReg64 .x19 + 72#64 ∧
      t.readReg64 .x2 = s.pc + BitVec.ofNat 64 (2184 - site.offset) := by
  cases site <;>
    simp (config := {decide := true}) [BufferSite.args, BufferSite.offset, runDecoded,
      updateOffset, staticCount, Crypto.SHA512Blocks.ARM64.Caller.countLiteralOffset,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, Crypto.ARM64.Imported.addWithCarry64_add, BitVec.add_assoc]

theorem BufferSite.enter_effect (site : BufferSite) {base : Word} (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) : BufferEntry site base s (site.enter s) := by
  obtain ⟨position, status, stack, memory, context, data, count⟩ := args_effect site s
  have jump := branch_effect (runDecoded site.args s) site.delta
  refine ⟨?_, ?_, jump.frame.trans stack, jump.status.trans status, jump.memory.trans memory,
    jump.hash.trans context, jump.data.trans data, ?_⟩
  · rw [show (site.enter s).pc = _ from jump.target, position, pc]
    cases site <;> simp only [BufferSite.offset, BufferSite.delta, BitVec.add_assoc] <;> rfl
  · rw [show (site.enter s).readReg64 .lr = _ from jump.link, position, pc]
    cases site <;> simp only [BufferSite.offset, BitVec.add_assoc] <;> rfl
  · rw [show (site.enter s).readReg64 .x2 = _ from jump.countPointer, count, pc]
    cases site <;> simp only [BufferSite.offset, BitVec.add_assoc] <;> rfl

theorem BufferSite.enter_replay (site : BufferSite) {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (live : s.status = .Running)
    (text : (update base).CodeLoaded s.mem) :
    ∃ e, Replay (update base) s (site.args ++ [.bl site.delta]) e (site.enter s) := by
  have args := args_effect site s
  have ready := args.2.1.trans live
  obtain ⟨_, front⟩ := fragment_replay site.args_checked pc text ready
  have pre := front.keeps_code (checkStraightLine_permitted site.args_checked) text
  cases site
  · have pos : (runDecoded (BufferSite.args .refill) s).pc = base + 136#64 := by
      rw [args.1, pc, BitVec.add_assoc]; rfl
    exact ⟨_, front.append (checked_branch (off := 136) (by decide) pos update_calls.1 pre ready)⟩
  · have pos : (runDecoded (BufferSite.args .unaligned) s).pc = base + 288#64 := by
      rw [args.1, pc, BitVec.add_assoc]; rfl
    exact ⟨_, front.append (checked_branch (off := 288) (by decide) pos update_calls.2.2 pre ready)⟩

open Crypto.SHA512Blocks.ARM64 (Subcall PubliclyAgrees returned CompressionResult snapshot argumentBlocks)
open Crypto.ARM64.Imported (instructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public call_observation_public)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)

theorem BufferSite.matched (site : BufferSite) {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (textS : (update base).CodeLoaded s.mem) (textT : (update base).CodeLoaded t.mem)
    (stack : s.sp = t.sp) (context : s.readReg64 .x19 = t.readReg64 .x19)
    (subS : Subcall (site.enter s) 1#64) (subT : Subcall (site.enter t) 1#64) :
    ∃ events,
      LinkedReplay s events (returned (site.enter s) 1) ∧
      LinkedReplay t events (returned (site.enter t) 1) ∧
      CompressionResult (site.enter s) (returned (site.enter s) 1)
        (argumentBlocks (snapshot (site.enter s) 1#64)) ∧
      CompressionResult (site.enter t) (returned (site.enter t) 1)
        (argumentBlocks (snapshot (site.enter t) 1#64)) ∧ events.length ≤ 16020 := by
  have es := site.enter_effect s pcS
  have et := site.enter_effect t pcT
  have aligned : PubliclyAgrees (site.enter s) (site.enter t) :=
    ⟨⟨es.target.trans et.target.symm, es.stack.trans (stack.trans et.stack.symm),
      es.data.trans ((congrArg (· + 72#64) context).trans et.data.symm),
      es.context.trans (context.trans et.context.symm)⟩,
      es.count.trans et.count.symm, es.link.trans et.link.symm⟩
  have argsS := args_effect site s
  have argsT := args_effect site t
  have readyS := argsS.2.1.trans liveS
  have readyT := argsT.2.1.trans liveT
  obtain ⟨_, frontS⟩ := fragment_replay site.args_checked pcS textS readyS
  obtain ⟨_, frontT⟩ := fragment_replay site.args_checked pcT textT readyT
  have permitted := checkStraightLine_permitted site.args_checked
  have forms : site.args.all linkedInstruction = true := by cases site <;> decide +kernel
  have regPublic : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, stack, by simp⟩
  have argsGood := replay_public frontS frontT regPublic (by intro h; exact Bool.noConfusion h) (by cases site <;> decide +kernel)
  have callForms : ([Arm64.Instr.bl site.delta] : List Arm64.Instr).all linkedInstruction = true := by cases site <;> decide +kernel
  have checked (u : Arm64.State) (pc : u.pc = base + BitVec.ofNat 64 site.offset)
      (alive : (runDecoded site.args u).status = .Running)
      (code : (update base).CodeLoaded (runDecoded site.args u).mem) :
      Replay (update base) (runDecoded site.args u) [.bl site.delta]
        [instructionObservation (.bl site.delta) (runDecoded site.args u)] (site.enter u) := by
    have args := args_effect site u
    cases site
    · have pos : (runDecoded (BufferSite.args .refill) u).pc = base + 136#64 := by
        rw [args.1, pc, BitVec.add_assoc]; rfl
      exact checked_branch (off := 136) (by decide) pos update_calls.1 code alive
    · have pos : (runDecoded (BufferSite.args .unaligned) u).pc = base + 288#64 := by
        rw [args.1, pc, BitVec.add_assoc]; rfl
      exact checked_branch (off := 288) (by decide) pos update_calls.2.2 code alive
  have callS := checked s pcS readyS (frontS.keeps_code permitted textS)
  have callT := checked t pcT readyT (frontT.keeps_code permitted textT)
  have callPublic := congrArg (fun ev => [ev]) (call_observation_public site.delta argsGood.2.pc argsGood.2.stack)
  obtain ⟨_, _, coreS, coreT, allowed, coreCost⟩ := subS.publicTrace subT aligned
  have goodCore : _ := Crypto.SHA512Blocks.ARM64.Caller.linkLocal allowed
  have callTLinked : LinkedReplay (runDecoded site.args t)
      [instructionObservation (.bl site.delta) (runDecoded site.args s)] (site.enter t) :=
    (congrArg (fun e => LinkedReplay (runDecoded site.args t) e (site.enter t)) callPublic.symm).mp
      (LinkedReplay.from callT callForms)
  refine ⟨_, ((LinkedReplay.from frontS forms).append (LinkedReplay.from callS callForms)).append
    (LinkedReplay.from coreS goodCore),
    ((argsGood.1.symm ▸ LinkedReplay.from frontT forms).append callTLinked).append
      (LinkedReplay.from coreT goodCore), subS.result, subT.result, ?_⟩
  simp only [List.length_append, frontS.event_count, List.length_cons, List.length_nil]
  change _ ≤ 16006 at coreCost
  have small : site.args.length ≤ 13 := by cases site <;> decide +kernel
  omega

open Crypto.SHA512Blocks.ARM64.Caller (FullBorrow direct_effect direct_replays fullEntry fullSite
  fullArgs fullBranch fullArgs_checked linkLocal)

theorem direct_matched {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 156#64) (pcT : t.pc = base + 156#64)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (textS : (update base).CodeLoaded s.mem) (textT : (update base).CodeLoaded t.mem)
    (stack : s.sp = t.sp) (context : s.readReg64 .x19 = t.readReg64 .x19)
    (data : s.readReg64 .x20 = t.readReg64 .x20) (count : s.readReg64 .x2 = t.readReg64 .x2)
    (alignedS : s.spAligned = true) (alignedT : t.spAligned = true)
    (writableS : s.mem.canWrite (s.sp + 96#64) 8 = true)
    (writableT : t.mem.canWrite (t.sp + 96#64) 8 = true)
    (subS : FullBorrow base s) (subT : FullBorrow base t) :
    let n := s.readReg64 .x2
    ∃ events,
      LinkedReplay s events (returned (fullEntry s) n.toNat) ∧
      LinkedReplay t events (returned (fullEntry t) n.toNat) ∧
      CompressionResult (fullEntry s) (returned (fullEntry s) n.toNat)
        (argumentBlocks (snapshot (fullEntry s) n)) ∧
      CompressionResult (fullEntry t) (returned (fullEntry t) n.toNat)
        (argumentBlocks (snapshot (fullEntry t) n)) ∧ events.length ≤ 16000 * n.toNat + 20 := by
  have es := direct_effect s pcS alignedS writableS
  have et := direct_effect t pcT alignedT writableT
  have admitsS := subS.admits pcS liveS alignedS writableS
  have admitsT : Subcall (fullEntry t) (s.readReg64 .x2) :=
    count.symm ▸ subT.admits pcT liveT alignedT writableT
  have same : PubliclyAgrees (fullEntry s) (fullEntry t) :=
    ⟨⟨es.target.trans et.target.symm, es.stack.trans (stack.trans et.stack.symm),
      es.data.trans (data.trans et.data.symm), es.context.trans (context.trans et.context.symm)⟩,
      es.pointer.trans ((congrArg (· + 96#64) stack).trans et.pointer.symm), es.link.trans et.link.symm⟩
  obtain ⟨_, frontS, callS⟩ := direct_replays s pcS liveS alignedS writableS textS
  obtain ⟨_, frontT, callT⟩ := direct_replays t pcT liveT alignedT writableT textT
  have regPublic : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, stack, by simp⟩
  have argsGood := replay_public frontS frontT regPublic (by intro h; exact Bool.noConfusion h) (by decide +kernel)
  have callPublic := congrArg (fun ev => [ev]) (call_observation_public 368#64 argsGood.2.pc argsGood.2.stack)
  have callForms : ([fullBranch] : List Arm64.Instr).all linkedInstruction = true := by decide +kernel
  have callTLinked : LinkedReplay (fullSite t) [instructionObservation fullBranch (fullSite s)] (fullEntry t) :=
    (congrArg (fun e => LinkedReplay (fullSite t) e (fullEntry t)) callPublic.symm).mp
      (LinkedReplay.from callT callForms)
  obtain ⟨_, _, coreS, coreT, allowed, coreCost⟩ := admitsS.publicTrace admitsT same
  have forms := linkLocal (checkStraightLine_permitted fullArgs_checked)
  refine ⟨_, ((LinkedReplay.from frontS forms).append (LinkedReplay.from callS callForms)).append
    (LinkedReplay.from coreS (linkLocal allowed)),
    ((argsGood.1.symm ▸ LinkedReplay.from frontT forms).append callTLinked).append
      (LinkedReplay.from coreT (linkLocal allowed)), admitsS.result, admitsT.result, ?_⟩
  simp only [List.length_append, frontS.event_count, callS.event_count, List.length_cons, List.length_nil]
  have small : fullArgs.length ≤ 13 := by decide +kernel
  omega

end Crypto.SHA512Update.ARM64
