import Proofs.SHA512Update.ARM64PublicTail

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64 (returned)
open Crypto.SHA512Blocks.ARM64.Caller (linkLocal fullEntry UpdateTailGrants updateReturned)
open Crypto.SHA512OneShot.ARM64 (updateBlockGate_effect_at)

def branchEvents (s : Arm64.State) (next : Word) : List InstructionObservation :=
  [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, next, s.sp, s.sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem block_observed (s : Arm64.State) :
    decodedEvents blockGate s = branchEvents s (runDecoded blockGate s).pc := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, (runDecoded blockGate s).pc, s.sp, (runDecoded blockGate s).sp, []⟩] :
      List InstructionObservation) = _
  rw [show (runDecoded blockGate s).sp = s.sp from (updateBlockGate_effect_at s 28#64).stack]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem align_observed (s : Arm64.State) :
    decodedEvents alignmentGate s = branchEvents s (runDecoded alignmentGate s).pc := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, (runDecoded alignmentGate s).pc, s.sp, (runDecoded alignmentGate s).sp, []⟩] :
      List InstructionObservation) = _
  rw [show (runDecoded alignmentGate s).sp = s.sp from (alignment_effect s).2.2.1]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem refill_observed (s : Arm64.State) :
    decodedEvents refillGate s = branchEvents s (runDecoded refillGate s).pc := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, (runDecoded refillGate s).pc, s.sp, (runDecoded refillGate s).sp, []⟩] :
      List InstructionObservation) = _
  rw [show (runDecoded refillGate s).sp = s.sp from (refill_gate_effect s).2.2.1]
  rfl

theorem blocks_matched {base s t} (ps : s.pc = base + 148#64) (pt : t.pc = base + 148#64)
    (ls : s.status = .Running) (lt : t.status = .Running)
    (cs : (program base).CodeLoaded s.mem) (ct : (program base).CodeLoaded t.mem)
    (sp : s.sp = t.sp) (len : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ events, LinkedReplay s events (runDecoded blockGate s) ∧
      LinkedReplay t events (runDecoded blockGate t) ∧ events.length ≤ 2 := by
  have es := updateBlockGate_effect_at s 28#64
  have et := updateBlockGate_effect_at t 28#64
  obtain ⟨_, a⟩ := fragment_replay block_checked ps cs (es.status.trans ls)
  obtain ⟨_, b⟩ := fragment_replay block_checked pt ct (et.status.trans lt)
  have cursor : (runDecoded blockGate s).pc = (runDecoded blockGate t).pc := by
    unfold blockGate
    rw [es.cursor, et.cursor, ps, pt, len]
  have eq : decodedEvents blockGate s = decodedEvents blockGate t := by
    rw [block_observed, block_observed, cursor]
    unfold branchEvents
    rw [ps, pt, sp]
  have forms := linkLocal (checkStraightLine_permitted block_checked)
  exact ⟨_, LinkedReplay.from a forms, (a.decoded_events.trans (eq.trans b.decoded_events.symm)).symm ▸
    LinkedReplay.from b forms, a.event_count.trans_le (by decide +kernel)⟩

def freshOutput (s : Arm64.State) (size : Nat) :=
  if messageCount s >>> 7 = 0#64 then shortOutput s
  else updateReturned (returned (fullEntry (tailOnly s)) (messageCount s >>> 7).toNat) (size % 128)

theorem fresh_matched_both {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (ascope : ScopedPermissions (updateScope base s ex) s.mem)
    (bscope : ScopedPermissions (updateScope base t ey) t.mem)
    (empty : fill s = 0#64) :
    ∃ outS outT events, LinkedReplay s events outS ∧ LinkedReplay t events outT ∧
      Crypto.SHA512Blocks.ARM64.Caller.OrdinaryABI s outS ∧ Crypto.SHA512Blocks.ARM64.Caller.OrdinaryABI t outT ∧ events.length ≤ 18000 * (messageCount s).toNat + 1000 ∧
      outS = freshOutput s m.bytes.size ∧
      outT = freshOutput t n.bytes.size := by
  have emptyT := pub.filled.symm.trans empty
  obtain ⟨_, ps, pt, prefixCost⟩ := prefix_matched a.opening b.opening pub
  have x := described_replays a.opening a.descriptor
  have y := described_replays b.opening b.descriptor
  have atS : (described s).pc = base + 148#64 := by rw [x.cursor, if_pos empty]
  have atT : (described t).pc = base + 148#64 := by rw [y.cursor, if_pos emptyT]
  have stack := x.stack.trans ((congrArg (· - 112#64) pub.stack).trans y.stack.symm)
  obtain ⟨_, bs, bt, blockCost⟩ := blocks_matched atS atT x.live y.live x.text y.text stack
    (x.remaining.trans (pub.length.trans y.remaining.symm))
  have e := updateBlockGate_effect_at (described s) 28#64
  have f := updateBlockGate_effect_at (described t) 28#64
  have pc {u} (h : (described u).pc = base + 148#64)
      (v : (described u).readReg64 .x21 = messageCount u) :
      (tailOnly u).pc = base + (if messageCount u >>> 7 = 0#64 then 180#64 else 156#64) := by
    rw [show (tailOnly u).pc = _ from (updateBlockGate_effect_at (described u) 28#64).cursor,
      h, v, BitVec.add_assoc]
    split <;> rfl
  have sameSP := e.stack.trans (stack.trans f.stack.symm)
  have sameCtx := e.context.trans (x.context.trans (pub.context.trans (f.context.trans y.context).symm))
  have sameSrc := e.source.trans (x.source.trans (pub.source.trans (f.source.trans y.source).symm))
  have textS := bs.keepsCode x.text
  have textT := bt.keepsCode y.text
  have liveS := e.status.trans x.live
  have liveT := f.status.trans y.live
  by_cases short : messageCount s >>> 7 = 0#64
  · have shortT : messageCount t >>> 7 = 0#64 := by rw [← pub.length]; exact short
    have startS := pc atS x.remaining
    have startT := pc atT y.remaining
    rw [if_pos short] at startS
    rw [if_pos shortT] at startT
    have grantsS := short_tail_grants a.opening a.descriptor a.updateMemory short
    have grantsT := short_tail_grants b.opening b.descriptor b.updateMemory shortT
    have count := congrArg BitVec.toNat pub.length
    have sameGrants : UpdateTailGrants t (tailOnly t) (messageCount s).toNat :=
      (congrArg (UpdateTailGrants t (tailOnly t)) count).mpr grantsT
    obtain ⟨_, ss, ts, tailCost⟩ := tail_matched grantsS sameGrants startS startT textS textT liveS liveT
      a.opening.live b.opening.live pub.stack pub.link sameSP sameSrc sameCtx
    refine ⟨_, _, _, (ps.append bs).append ss, (pt.append bt).append ts,
      (tail_returns grantsS startS textS liveS a.opening.live).abi,
      (tail_returns sameGrants startT textT liveT b.opening.live).abi, ?_, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp only [freshOutput, shortOutput, if_pos short, if_pos empty]
    · simp only [freshOutput, shortOutput, if_pos shortT, if_pos emptyT]
      rw [pub.length]
  · have shortT : messageCount t >>> 7 ≠ 0#64 := by rw [← pub.length]; exact short
    have startS := pc atS x.remaining
    have startT := pc atT y.remaining
    rw [if_neg short] at startS
    rw [if_neg shortT] at startT
    obtain ⟨alignedS, writeS, borrowS⟩ := fresh_direct_admission a ascope empty
    obtain ⟨alignedT, writeT, borrowT⟩ := fresh_direct_admission b bscope emptyT
    have blocksS : (tailOnly s).readReg64 .x2 = messageCount s >>> 7 :=
      e.count.trans (congrArg (fun q : Word => q >>> 7) x.remaining)
    have blocksT : (tailOnly t).readReg64 .x2 = messageCount t >>> 7 :=
      f.count.trans (congrArg (fun q : Word => q >>> 7) y.remaining)
    have blocks := congrArg (fun q : Word => q >>> 7) pub.length
    obtain ⟨_, ss, ts, _, _, coreCost⟩ := direct_matched startS startT liveS liveT textS textT sameSP sameCtx sameSrc
      (blocksS.trans (blocks.trans blocksT.symm)) alignedS alignedT writeS writeT borrowS borrowT
    rw [blocksS] at ss ts coreCost
    have countBlocks := congrArg BitVec.toNat blocks
    let tailS := returned (fullEntry (tailOnly s)) (messageCount s >>> 7).toNat
    let tailT := returned (fullEntry (tailOnly t)) (messageCount t >>> 7).toNat
    have traceT : LinkedReplay (tailOnly t) _ tailT := countBlocks ▸ ts
    obtain ⟨_, endS, _, _, _, resultS, loadS, readyS, ctxS, srcS, _⟩ :=
      no_buffer_direct a.opening a.descriptor empty short alignedS writeS borrowS
    obtain ⟨_, endT, _, _, _, resultT, loadT, readyT, ctxT, srcT, _⟩ :=
      no_buffer_direct b.opening b.descriptor emptyT shortT alignedT writeT borrowT
    have grantsS := fresh_tail_admission a ascope empty short
    have grantsT := fresh_tail_admission b bscope emptyT shortT
    have rem := congrArg (· % 128) ((a.payload_count.symm.trans (congrArg BitVec.toNat pub.length)).trans b.payload_count)
    have sameGrants : UpdateTailGrants t tailT (m.bytes.size % 128) :=
      (congrArg (UpdateTailGrants t tailT) rem).mpr grantsT
    have stk := resultS.stack.trans ((show (fullEntry (tailOnly s)).sp = (tailOnly s).sp from
      (Crypto.SHA512Blocks.ARM64.Caller.direct_effect _ startS alignedS writeS).stack).trans
      (sameSP.trans ((Crypto.SHA512Blocks.ARM64.Caller.direct_effect _ startT alignedT writeT).stack.symm.trans resultT.stack.symm)))
    have source := srcS.trans ((congrArg₂ (fun p q : Word => p + (q <<< 7)) pub.source blocks).trans srcT.symm)
    obtain ⟨_, finS, finT, tailCost⟩ := tail_matched grantsS sameGrants endS endT loadS loadT readyS readyT
      a.opening.live b.opening.live pub.stack pub.link stk source (ctxS.trans (pub.context.trans ctxT.symm))
    refine ⟨_, _, _, ((ps.append bs).append ss).append finS, ((pt.append bt).append traceT).append finT,
      (tail_returns grantsS endS loadS readyS a.opening.live).abi,
      (tail_returns sameGrants endT loadT readyT b.opening.live).abi, ?_, ?_, ?_⟩
    · simp only [List.length_append]
      have bound : (messageCount s >>> 7).toNat ≤ (messageCount s).toNat := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_self _ _
      have tiny : m.bytes.size % 128 < 128 := Nat.mod_lt _ (by decide)
      omega
    · simp only [freshOutput, if_neg short]
    · simp only [freshOutput, if_neg shortT, ← rem, tailT]

theorem fresh_matched {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (ascope : ScopedPermissions (updateScope base s ex) s.mem)
    (bscope : ScopedPermissions (updateScope base t ey) t.mem)
    (empty : fill s = 0#64) :
    ∃ outS outT events, LinkedReplay s events outS ∧ LinkedReplay t events outT ∧
      Crypto.SHA512Blocks.ARM64.Caller.OrdinaryABI s outS ∧ Crypto.SHA512Blocks.ARM64.Caller.OrdinaryABI t outT ∧ events.length ≤ 18000 * (messageCount s).toNat + 1000 ∧
      outS = freshOutput s m.bytes.size := by
  obtain ⟨o, p, events, left, right, abiL, abiR, cost, shapeL, _⟩ :=
    fresh_matched_both a b pub ascope bscope empty
  exact ⟨o, p, events, left, right, abiL, abiR, cost, shapeL⟩

end Crypto.SHA512Update.ARM64
