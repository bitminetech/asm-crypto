import Proofs.SHA512Update.ARM64PublicAligned

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded BorrowEnvironment CPUProjection SameCellsOn)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (linkLocal OrdinaryABI UpdateTailGrants updateReturned)
open Crypto.SHA512Final.ARM64 (FramedSchedule)

private theorem unaligned_check_checked : checkStraightLine program 240 unalignedCheck = true := by decide +kernel

theorem unaligned_check_matched {base s t} (pub : UnalignedPublic s t)
    (ps : s.pc = base + 240#64) (pt : t.pc = base + 240#64)
    (ls : s.status = .Running) (lt : t.status = .Running)
    (cs : (program base).CodeLoaded s.mem) (ct : (program base).CodeLoaded t.mem) :
    ∃ events, LinkedReplay s events (runDecoded unalignedCheck s) ∧ LinkedReplay t events (runDecoded unalignedCheck t) ∧ events.length ≤ 2 := by
  have es := unalignedCheck_effect s
  have et := unalignedCheck_effect t
  obtain ⟨_, a⟩ := fragment_replay unaligned_check_checked ps cs (es.2.2.2.2.trans ls)
  obtain ⟨_, b⟩ := fragment_replay unaligned_check_checked pt ct (et.2.2.2.2.trans lt)
  have same : decodedEvents unalignedCheck s = decodedEvents unalignedCheck t := by
    rw [unalignedCheck_observed, unalignedCheck_observed, ps, pt, pub.stack, pub.remaining]
  have forms := linkLocal (checkStraightLine_permitted unaligned_check_checked)
  exact ⟨_, LinkedReplay.from a forms, (a.decoded_events.trans (same.trans b.decoded_events.symm)).symm ▸
    LinkedReplay.from b forms, a.event_count.trans_le (by decide +kernel)⟩

set_option maxRecDepth 8192 in
theorem unaligned_matched_both {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (ascope : ScopedPermissions (updateScope base s ex) s.mem)
    (bscope : ScopedPermissions (updateScope base t ey) t.mem)
    (active : fill s ≠ 0#64) (complete : 128 ≤ (fill s).toNat + (messageCount s).toNat)
    (unaligned : (refillAlignedState s (refillCount s)).readReg64 .x20 &&& 7#64 ≠ 0#64) :
    ∃ outS outT events, LinkedReplay s events outS ∧ LinkedReplay t events outT ∧
      OrdinaryABI s outS ∧ OrdinaryABI t outT ∧ events.length ≤ 18000 * m.bytes.size + 18000 ∧
      outS = updateReturned (slowTail s ((m.bytes.size - refillCount s) / 128)) ((m.bytes.size - refillCount s) % 128) ∧
      outT = updateReturned (slowTail t ((n.bytes.size - refillCount t) / 128)) ((n.bytes.size - refillCount t) % 128) := by
  have activeT : fill t ≠ 0#64 := by rw [← pub.filled]; exact active
  have completeT : 128 ≤ (fill t).toNat + (messageCount t).toNat := by rw [← pub.filled, ← pub.length]; exact complete
  obtain ⟨_, rs, rt, same, aPC, bPC, aLive, bLive, aCode, bCode, resumeCost⟩ := refill_resume_matched a b pub active complete
  have unalignedT : (refillAlignedState t (refillCount t)).readReg64 .x20 &&& 7#64 ≠ 0#64 := by
    rw [← same.source]; exact unaligned
  obtain ⟨_, startS, startT, alignCost⟩ := alignment_matched aPC bPC aLive bLive aCode bCode same.stack same.source
  let x := refillSlowStart s (refillCount s)
  let y := refillSlowStart t (refillCount t)
  let q := (m.bytes.size - refillCount s) / 128
  let z := (n.bytes.size - refillCount t) / 128
  have count : q = z := congrArg (· / 128) (pub.remaining a b)
  have siteS := refill_slow_site a active complete unaligned
  have siteT := refill_slow_site b activeT completeT unalignedT
  have agree (r : Arm64.Reg) (h : (refillAlignedState s (refillCount s)).readReg64 r =
      (refillAlignedState t (refillCount t)).readReg64 r) : x.readReg64 r = y.readReg64 r :=
    (alignment_read _ r).trans (h.trans (alignment_read _ r).symm)
  have startPublic : UnalignedPublic x y :=
    ⟨(alignment_effect _).2.2.1.trans (same.stack.trans (alignment_effect _).2.2.1.symm),
      agree .x20 same.source, agree .x19 same.context, agree .x21 same.remaining⟩
  have grantsS := siteS.rounds_grants a ascope
  have grantsT := siteT.rounds_grants b bscope
  have eqS : ((x.readReg64 .x21).toNat / 128) = q := by rw [siteS.remaining]
  have eqT : ((y.readReg64 .x21).toNat / 128) = q := by rw [siteT.remaining, count]
  obtain ⟨_, loopS, loopT, loopPublic, loopCost⟩ := unaligned_rounds_matched q startPublic
    (fun i h => grantsS i (eqS.symm ▸ h)) (fun i h => grantsT i (eqT.symm ▸ h)) siteS.live siteT.live
  have reachS := siteS.rounds a ascope q (by rw [eqS])
  have reachT := siteT.rounds b bscope q (by rw [eqT])
  obtain ⟨_, lastS, lastT, exitCost⟩ := unaligned_check_matched loopPublic reachS.pc reachT.pc reachS.live reachT.live
    (loopS.keepsCode (startS.keepsCode aCode)) (loopT.keepsCode (startT.keepsCode bCode))
  have finishS := refill_slow_tail a ascope active complete unaligned
  have finishT := refill_slow_tail b bscope activeT completeT unalignedT
  obtain ⟨_, pathS⟩ := finishS.reached
  obtain ⟨_, pathT⟩ := finishT.reached
  have tailS := tail_admission a pathS finishS.tail
  have tailT := tail_admission b pathT finishT.tail
  have tailT' : UpdateTailGrants t (slowTail t z) ((m.bytes.size - refillCount s) % 128) :=
    (congrArg (UpdateTailGrants t (slowTail t z)) (congrArg (· % 128) (pub.remaining a b))).mpr tailT
  have left := ((rs.append startS).append loopS).append lastS
  have right : LinkedReplay t _ (slowTail t z) := count ▸ ((rt.append startT).append loopT).append lastT
  have afterS := unalignedCheck_effect (slowRounds s q)
  have afterT := unalignedCheck_effect (slowRounds t q)
  have stack : (slowTail s q).sp = (slowTail t q).sp :=
    afterS.2.2.2.1.trans (loopPublic.stack.trans afterT.2.2.2.1.symm)
  have checkReg (u : Arm64.State) (r : Arm64.Reg) :
      (runDecoded unalignedCheck u).readReg64 r = u.readReg64 r := by
    unfold Arm64.State.readReg64
    rw [(unalignedCheck_effect u).2.2.1, (unalignedCheck_effect u).2.2.2.1]
  have read (r : Arm64.Reg) (h : (slowRounds s q).readReg64 r = (slowRounds t q).readReg64 r) :
      (slowTail s q).readReg64 r = (slowTail t z).readReg64 r :=
    ((checkReg _ r).trans (h.trans (checkReg _ r).symm)).trans
      (congrArg (fun k => (slowTail t k).readReg64 r) count)
  obtain ⟨_, endS, endT, retCost⟩ := tail_matched tailS tailT' finishS.cursor finishT.cursor finishS.code finishT.code
    finishS.live finishT.live a.live b.live pub.stack pub.link
    (stack.trans (congrArg (fun k => (slowTail t k).sp) count))
    (read .x20 loopPublic.source) (read .x19 loopPublic.context)
  refine ⟨_, _, _, left.append endS, right.append endT,
    (tail_returns tailS finishS.cursor finishS.code finishS.live a.live).abi,
    (tail_returns tailT' finishT.cursor finishT.code finishT.live b.live).abi, ?_, rfl, ?_⟩
  · simp only [List.length_append]
    have qFits : q ≤ m.bytes.size := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have kFits : refillCount s ≤ m.bytes.size := (refillCount_fits s).trans_eq a.payload_count
    have tiny : (m.bytes.size - refillCount s) % 128 < 128 := Nat.mod_lt _ (by decide)
    omega
  · rw [pub.remaining a b]

theorem unaligned_matched {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (ascope : ScopedPermissions (updateScope base s ex) s.mem)
    (bscope : ScopedPermissions (updateScope base t ey) t.mem)
    (active : fill s ≠ 0#64) (complete : 128 ≤ (fill s).toNat + (messageCount s).toNat)
    (unaligned : (refillAlignedState s (refillCount s)).readReg64 .x20 &&& 7#64 ≠ 0#64) :
    ∃ outS outT events, LinkedReplay s events outS ∧ LinkedReplay t events outT ∧
      OrdinaryABI s outS ∧ OrdinaryABI t outT ∧ events.length ≤ 18000 * m.bytes.size + 18000 ∧
      outS = updateReturned (slowTail s ((m.bytes.size - refillCount s) / 128)) ((m.bytes.size - refillCount s) % 128) := by
  obtain ⟨o, p, events, left, right, abiL, abiR, cost, shapeL, _⟩ :=
    unaligned_matched_both a b pub ascope bscope active complete unaligned
  exact ⟨o, p, events, left, right, abiL, abiR, cost, shapeL⟩

theorem serial_matched {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (ascope : ScopedPermissions (updateScope base s ex) s.mem)
    (bscope : ScopedPermissions (updateScope base t ey) t.mem) :
    ∃ outS outT events, LinkedReplay s events outS ∧ LinkedReplay t events outT ∧
      OrdinaryABI s outS ∧ OrdinaryABI t outT := by
  by_cases empty : fill s = 0#64
  · obtain ⟨o, p, e, x, y, ax, ay, _, _⟩ := fresh_matched a b pub ascope bscope empty
    exact ⟨o, p, e, x, y, ax, ay⟩
  by_cases short : (fill s).toNat + (messageCount s).toNat < 128
  · obtain ⟨events, rs, rt, abiS, abiT, _⟩ := partial_matched a b pub empty short
    exact ⟨_, _, events, rs, rt, abiS, abiT⟩
  have complete := Nat.le_of_not_gt short
  by_cases aligned : (refillAlignedState s (refillCount s)).readReg64 .x20 &&& 7#64 = 0#64
  · obtain ⟨o, p, e, x, y, ax, ay, _, _⟩ := aligned_matched a b pub ascope bscope empty complete aligned
    exact ⟨o, p, e, x, y, ax, ay⟩
  · obtain ⟨o, p, e, x, y, ax, ay, _, _⟩ := unaligned_matched a b pub ascope bscope empty complete aligned
    exact ⟨o, p, e, x, y, ax, ay⟩

theorem scheduled_matched {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (ascope : ScopedPermissions (updateScope base s ex) s.mem)
    (bscope : ScopedPermissions (updateScope base t ey) t.mem)
    (envS : BorrowEnvironment (updateScope base s ex) (fun _ => True))
    (envT : BorrowEnvironment (updateScope base t ey) (fun _ => True))
    (tickS tickT : Nat) (actualS actualT : Arm64.State)
    (regsS : CPUProjection s = CPUProjection actualS) (regsT : CPUProjection t = CPUProjection actualT)
    (cellsS : SameCellsOn (updateScope base s ex).protected s.mem (Crypto.BlsFpSqrt.ARM64.Restricted.restrictMem (updateScope base s ex) actualS.mem))
    (cellsT : SameCellsOn (updateScope base t ey).protected t.mem (Crypto.BlsFpSqrt.ARM64.Restricted.restrictMem (updateScope base t ey) actualT.mem)) :
    ∃ outS outT events, (∀ fpcr, FramedSchedule envS tickS ⟨actualS, fpcr⟩ events ⟨outS, fpcr⟩) ∧
      (∀ fpcr, FramedSchedule envT tickT ⟨actualT, fpcr⟩ events ⟨outT, fpcr⟩) ∧
      OrdinaryABI actualS outS ∧ OrdinaryABI actualT outT := by
  obtain ⟨_, _, events, ls, lt, abiS, abiT⟩ := serial_matched a b pub ascope bscope
  obtain ⟨outS, schedS, _, _, doneS, _⟩ := native_restricted_schedule ls ascope envS tickS actualS regsS cellsS abiS
  obtain ⟨outT, schedT, _, _, doneT, _⟩ := native_restricted_schedule lt bscope envT tickT actualT regsT cellsT abiT
  exact ⟨outS, outT, events, schedS, schedT, doneS, doneT⟩

end Crypto.SHA512Update.ARM64
