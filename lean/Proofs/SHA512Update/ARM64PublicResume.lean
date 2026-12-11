import Proofs.SHA512Update.ARM64PublicRefill

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (linkLocal OrdinaryABI)

abbrev afterRefill (s : Arm64.State) := refillRouted (described s) (refillCount s)

theorem partial_matched {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (active : fill s ≠ 0#64) (short : (fill s).toNat + (messageCount s).toNat < 128) :
    ∃ events, LinkedReplay s events (finish (afterRefill s)) ∧ LinkedReplay t events (finish (afterRefill t)) ∧
      OrdinaryABI s (finish (afterRefill s)) ∧ OrdinaryABI t (finish (afterRefill t)) ∧ events.length ≤ 5 * refillCount s + 60 := by
  have activeT : fill t ≠ 0#64 := by rw [← pub.filled]; exact active
  have x := described_replays a.opening a.descriptor
  have y := described_replays b.opening b.descriptor
  have p := described_public a b pub
  have sameN := refill_count_matched pub
  have cs := refill_copy_grants a.opening a.descriptor a.updateMemory active
  have ct := refill_copy_grants b.opening b.descriptor b.updateMemory activeT
  have grantsT : Crypto.SHA512OneShot.ARM64.CopyGrants (refillStarted (described t)) (refillCount s) :=
    (congrArg (Crypto.SHA512OneShot.ARM64.CopyGrants (refillStarted (described t))) sameN).mpr ct
  have atS : (described s).pc = base + 64#64 := by rw [x.cursor, if_neg active]
  have atT : (described t).pc = base + 64#64 := by rw [y.cursor, if_neg activeT]
  obtain ⟨_, pS, pT, prefixCost⟩ := prefix_matched a.opening b.opening pub
  obtain ⟨_, rs, rt, samePC, copyCost⟩ := refill_matched p atS atT x.live y.live x.text y.text cs grantsT
  have rt' : LinkedReplay (described t) _ (afterRefill t) := sameN ▸ rt
  have samePC' : (afterRefill s).pc = (afterRefill t).pc :=
    samePC.trans (congrArg (fun k => (refillRouted (described t) k).pc) sameN)
  have rsView := refill_view (described s) (refillCount s) cs
  have rtView := refill_view (described t) (refillCount t) ct
  have savedS := refill_return_placement a.opening a.descriptor a.updateMemory active
  have savedT := refill_return_placement b.opening b.descriptor b.updateMemory activeT
  have atReturn : (afterRefill s).pc = base + 208#64 := by
    have filled : (afterRefill s).readReg64 .x22 = fill s + messageCount s := by
      rw [rsView.filled, x.fillCount, show refillCount s = (messageCount s).toNat from Nat.min_eq_left (by omega),
        show BitVec.ofNat 64 (messageCount s).toNat = messageCount s from by simp]
    have g := refill_gate_effect (refillCopied (described s) (refillCount s))
    have same : (refillCopied (described s) (refillCount s)).readReg64 .x22 = (afterRefill s).readReg64 .x22 := by
      unfold Arm64.State.readReg64
      rw [show (afterRefill s).regs = _ from g.2.1, show (afterRefill s).sp = _ from g.2.2.1]
    have copyPC : (refillCopied (described s) (refillCount s)).pc = base + 116#64 := by
      rw [show (refillCopied (described s) (refillCount s)).pc = _ from
        (Crypto.SHA512OneShot.ARM64.copyBuffer_data _ _ cs).1,
        show (refillStarted (described s)).pc = _ from (refill_effect (described s)).cursor,
        atS, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have short' : ((fill s + messageCount s).toNat) < 128 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      exact short
    rw [show (afterRefill s).pc = _ from g.1, same, filled, if_pos short', copyPC, BitVec.add_assoc]
    rfl
  have atReturnT := samePC'.symm.trans atReturn
  have textS := rs.keepsCode x.text
  have textT := rt'.keepsCode y.text
  have liveS := rsView.status.trans x.live
  have liveT := rtView.status.trans y.live
  obtain ⟨_, ss, ts, retCost⟩ := return_matched savedS savedT atReturn atReturnT textS textT liveS liveT a.live b.live
    pub.stack pub.link
  refine ⟨_, (pS.append rs).append ss, (pT.append rt').append ts,
    (return_exact atReturn liveS a.live textS savedS).2.2,
    (return_exact atReturnT liveT b.live textT savedT).2.2, ?_⟩
  simp only [List.length_append]
  omega

theorem alignment_matched {base s t}
    (ps : s.pc = base + 140#64) (pt : t.pc = base + 140#64)
    (ls : s.status = .Running) (lt : t.status = .Running)
    (cs : (program base).CodeLoaded s.mem) (ct : (program base).CodeLoaded t.mem)
    (sp : s.sp = t.sp) (src : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ events, LinkedReplay s events (runDecoded alignmentGate s) ∧
      LinkedReplay t events (runDecoded alignmentGate t) ∧ events.length ≤ 2 := by
  have es := alignment_effect s
  have et := alignment_effect t
  obtain ⟨_, a⟩ := fragment_replay alignment_checked ps cs (es.2.2.2.2.trans ls)
  obtain ⟨_, b⟩ := fragment_replay alignment_checked pt ct (et.2.2.2.2.trans lt)
  have same : decodedEvents alignmentGate s = decodedEvents alignmentGate t := by
    rw [align_observed, align_observed, es.1, et.1]
    unfold branchEvents
    rw [ps, pt, sp, src]
  have forms := linkLocal (checkStraightLine_permitted alignment_checked)
  exact ⟨_, LinkedReplay.from a forms, (a.decoded_events.trans (same.trans b.decoded_events.symm)).symm ▸
    LinkedReplay.from b forms, a.event_count.trans_le (by decide +kernel)⟩

theorem refill_resume_matched {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (active : fill s ≠ 0#64) (complete : 128 ≤ (fill s).toNat + (messageCount s).toNat) :
    let u := refillAlignedState s (refillCount s)
    let v := refillAlignedState t (refillCount t)
    ∃ events, LinkedReplay s events u ∧ LinkedReplay t events v ∧ UnalignedPublic u v ∧
      u.pc = base + 140#64 ∧ v.pc = base + 140#64 ∧ u.status = .Running ∧ v.status = .Running ∧
      (program base).CodeLoaded u.mem ∧ (program base).CodeLoaded v.mem ∧ events.length ≤ 5 * refillCount s + 16100 := by
  have activeT : fill t ≠ 0#64 := by rw [← pub.filled]; exact active
  have completeT : 128 ≤ (fill t).toNat + (messageCount t).toNat := by rw [← pub.filled, ← pub.length]; exact complete
  have x := described_replays a.opening a.descriptor
  have y := described_replays b.opening b.descriptor
  have pubD := described_public a b pub
  have pa := full_refill_place_from_regions a.opening a.descriptor a.updateMemory a.updateImage active complete
  have pb := full_refill_place_from_regions b.opening b.descriptor b.updateMemory b.updateImage activeT completeT
  have sameN := refill_count_matched pub
  have grantsT : Crypto.SHA512OneShot.ARM64.CopyGrants (refillStarted (described t)) (refillCount s) :=
    (congrArg (Crypto.SHA512OneShot.ARM64.CopyGrants (refillStarted (described t))) sameN).mpr pb.copy
  obtain ⟨_, ps, pt, prefixCost⟩ := prefix_matched a.opening b.opening pub
  obtain ⟨_, rs, rt, _, refillCost⟩ := refill_matched pubD pa.pc pb.pc pa.live pb.live pa.text pb.text pa.copy grantsT
  have rt' : LinkedReplay (described t) _ (afterRefill t) := sameN ▸ rt
  obtain ⟨_, gateS, liveS⟩ := full_refill_to_call pa.pc pa.live pa.text pa.copy pa.complete
  obtain ⟨_, gateT, liveT⟩ := full_refill_to_call pb.pc pb.live pb.text pb.copy pb.complete
  have subS := BufferSite.refill.subcall pa.buffer gateS liveS
  have subT := BufferSite.refill.subcall pb.buffer gateT liveT
  have ra := refill_view (described s) (refillCount s) pa.copy
  have rb := refill_view (described t) (refillCount t) pb.copy
  obtain ⟨_, ss, ts, _, _, coreCost⟩ := BufferSite.refill.matched gateS gateT liveS liveT
    (rs.keepsCode x.text) (rt'.keepsCode y.text) (ra.stack.trans (pubD.stack.trans rb.stack.symm))
    (ra.context.trans (pubD.context.trans rb.context.symm)) subS subT
  obtain ⟨_, _, aPC, aLive, aCode, aSP, aCtx, aSrc, aLen⟩ := full_refill_resume pa
  obtain ⟨_, _, bPC, bLive, bCode, bSP, bCtx, bSrc, bLen⟩ := full_refill_resume pb
  have same : UnalignedPublic (refillAlignedState s (refillCount s)) (refillAlignedState t (refillCount t)) :=
    ⟨aSP.trans (pubD.stack.trans bSP.symm),
      aSrc.trans ((congrArg₂ (fun p k : Word => p + k) pubD.source (congrArg (BitVec.ofNat 64) sameN)).trans bSrc.symm),
      aCtx.trans (pubD.context.trans bCtx.symm),
      aLen.trans ((congrArg₂ (fun p k : Word => p - k) pubD.length (congrArg (BitVec.ofNat 64) sameN)).trans bLen.symm)⟩
  refine ⟨_, (ps.append rs).append ss, (pt.append rt').append ts, same, aPC, bPC, aLive, bLive, aCode, bCode, ?_⟩
  simp only [List.length_append]
  omega

end Crypto.SHA512Update.ARM64
