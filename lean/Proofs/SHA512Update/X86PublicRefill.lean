import Proofs.SHA512Update.X86PublicPaths

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (updateCountWord updateLengthWord)
open Crypto.SHA512Blocks.X86_64.Caller (tailReturned updateFetch skipBlocks)

private theorem PublicEntry.remaining {s t} (pub : PublicEntry s t) : refillRemaining s = refillRemaining t := by
  simp only [refillRemaining, pub.length, pub.refillLength]

private theorem PublicEntry.enough {s t} (pub : PublicEntry s t)
    (left : 128 ≤ fillCount s + (updateLengthWord s).toNat) : 128 ≤ fillCount t + (updateLengthWord t).toNat := by
  simpa only [fillCount, pub.fill, pub.length] using left

private theorem PublicEntry.remainingBlocks {s t} (pub : PublicEntry s t) :
    refillDirectCount s = refillDirectCount t :=
  congrArg (fun v : Val => v >>> (7 : Nat)) pub.remaining

private theorem PublicEntry.residual {s t} (pub : PublicEntry s t) : refillResidual s = refillResidual t :=
  congrArg (fun v : Val => v.toNat % 128) pub.remaining

private theorem PublicEntry.refillOffset {s t} (pub : PublicEntry s t) :
    refillCount s + refillDirectBytes s = refillCount t + refillDirectBytes t := by
  simp only [refillDirectBytes, pub.refillLength, pub.remainingBlocks]

private theorem refill_matched {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t) (activeS : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat) :
    ∃ es, UpdateReplay root a s es (refillBlockStart s (refillCount s)) ∧
      UpdateReplay root b t es (refillBlockStart t (refillCount t)) ∧ es.length ≤ 16 * refillCount s + 10132 := by
  have activeT : updateCountWord t &&& 127#64 ≠ 0#64 := pub.fill ▸ activeS
  obtain ⟨same, fill⟩ := refill_public left right pub activeS activeT
  have x : FullRefill root a (afterSkip s) (refillCount s) := by
    simpa only [BitVec.add_sub_cancel] using left.full_refill_plan activeS enough
  have y : FullRefill root b (afterSkip t) (refillCount s) := by
    rw [pub.refillLength]
    simpa only [BitVec.add_sub_cancel] using right.full_refill_plan activeT (pub.enough enough)
  obtain ⟨_, fs, ft, _, _, refillCost⟩ := full_refill_matched x y same.source same.context same.stack fill
  obtain ⟨_, ps, pt, prefixCost⟩ := prefix_matched left right pub
  refine ⟨_, ps.append fs, pt.append (pub.refillLength ▸ ft), ?_⟩
  simp only [List.length_append]
  omega

theorem aligned_refill_matched {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t) (activeS : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat)
    (aligned : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64) :
    ∃ es outS outT, UpdateReplay root a s es outS ∧ UpdateReplay root b t es outT ∧
      es.length ≤ 16 * refillCount s + 16 * refillResidual s + 10008 * (refillDirectCount s).toNat + 10300 ∧
      (if refillDirectCount s = 0#64 then
        outS = tailReturned (refillBlockGate s (refillCount s)) (refillResidual s) ∧
        outT = tailReturned (refillBlockGate t (refillCount t)) (refillResidual t)
      else outS = tailReturned (refillDirectEnd s) (refillResidual s) ∧
        outT = tailReturned (refillDirectEnd t) (refillResidual t)) := by
  have activeT : updateCountWord t &&& 127#64 ≠ 0#64 := pub.fill ▸ activeS
  obtain ⟨same, _⟩ := refill_public left right pub activeS activeT
  have alignedT : ((afterSkip t).regs.get .rbp + BitVec.ofNat 64 (refillCount t)) &&& 7#64 = 0#64 := by
    rwa [← same.source, ← pub.refillLength]
  have x := left.aligned_refill_gate activeS enough aligned
  have y := right.aligned_refill_gate activeT (pub.enough enough) alignedT
  have xp := x.advance.pc
  have yp := y.advance.pc
  rw [if_pos aligned] at xp
  rw [if_pos alignedT] at yp
  obtain ⟨_, fs, ft, refillCost⟩ := refill_matched left right pub activeS enough
  obtain ⟨_, gs, gt, gateCost⟩ := matchedFragment (updateFetch root) x.gate y.gate
    (gateObserved x.advance.live y.advance.live (xp.trans yp.symm))
  have hs := fs.append gs
  have ht := ft.append gt
  by_cases short : refillDirectCount s = 0#64
  · have shortT : refillDirectCount t = 0#64 := pub.remainingBlocks ▸ short
    have ls := left.aligned_short_site x short
    have lt : TailSite (root + 176#64) t (refillBlockGate t (refillCount t)) n
        (refillCount t) (refillResidual s) := pub.residual.symm ▸ right.aligned_short_site y shortT
    obtain ⟨_, rs, rt, tailCost⟩ := tail_site_matched left right pub ls lt (payload_public left right pub pub.refillLength)
    refine ⟨_, _, _, hs.append rs, ht.append (pub.residual ▸ rt), ?_,
      by simp only [if_pos short, and_self]⟩
    simp only [List.length_append, gateCost]
    have : skipBlocks.length ≤ 8 := by decide +kernel
    omega
  · have nonzeroT : refillDirectCount t ≠ 0#64 := pub.remainingBlocks ▸ short
    have l := left.aligned_refill_direct x aligned (left.refill_entry activeS).source short
    have r := right.aligned_refill_direct y alignedT (right.refill_entry activeT).source nonzeroT
    have lp : DirectPlacement root a (refillBlockGate s (refillCount s)) := by
      simpa only [BitVec.add_sub_cancel] using l.place
    have rp : DirectPlacement root b (refillBlockGate t (refillCount t)) := by
      simpa only [BitVec.add_sub_cancel] using r.place
    have stack := x.stack.trans ((congrArg (· - 56#64) pub.stack).trans y.stack.symm)
    have context := x.context.trans (pub.context.trans y.context.symm)
    have sourceEq := congrArg₂ (· + ·) pub.source (congrArg (BitVec.ofNat 64) pub.refillLength)
    have source := x.source.trans (sourceEq.trans y.source.symm)
    have count := x.count.trans (pub.remainingBlocks.trans y.count.symm)
    obtain ⟨es, cs, ct, coreCost⟩ := direct_compression_matched lp rp stack context source count
    have ls : UpdateReplay root a (refillBlockGate s (refillCount s)) es (refillDirectEnd s) := by
      simpa only [x.count] using cs
    have lt : UpdateReplay root b (refillBlockGate t (refillCount t)) es (refillDirectEnd t) := by
      simpa only [count, y.count] using ct
    have finishT : TailSite (root + 176#64) t (refillDirectEnd t) n
        (refillCount t + refillDirectBytes t) (refillResidual s) := pub.residual.symm ▸ right.aligned_direct_site y r
    obtain ⟨_, rs, rt, tailCost⟩ := tail_site_matched left right pub (left.aligned_direct_site x l) finishT
      (payload_public left right pub pub.refillOffset)
    rw [x.count] at coreCost
    change es.length ≤ 10008 * (refillDirectCount s).toNat + 40 at coreCost
    refine ⟨_, _, _, (hs.append ls).append rs, (ht.append lt).append (pub.residual ▸ rt), ?_,
      by simp only [if_neg short, and_self]⟩
    simp only [List.length_append, gateCost]
    have : skipBlocks.length ≤ 8 := by decide +kernel
    omega

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 600000 in
theorem unaligned_refill_matched {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t) (activeS : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat)
    (unaligned : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 ≠ 0#64) :
    ∃ es, UpdateReplay root a s es (tailReturned (slowExit (slowRefillStop s)) (refillResidual s)) ∧
      UpdateReplay root b t es (tailReturned (slowExit (slowRefillStop t)) (refillResidual t)) ∧
      es.length ≤ 16 * refillCount s + 16 * refillResidual s + 12200 * (refillDirectCount s).toNat + 10300 := by
  have activeT : updateCountWord t &&& 127#64 ≠ 0#64 := pub.fill ▸ activeS
  obtain ⟨same, _⟩ := refill_public left right pub activeS activeT
  have unalignedT : ((afterSkip t).regs.get .rbp + BitVec.ofNat 64 (refillCount t)) &&& 7#64 ≠ 0#64 := by
    rwa [← same.source, ← pub.refillLength]
  have x := left.unaligned_rounds activeS enough unaligned
  have y := right.unaligned_rounds activeT (pub.enough enough) unalignedT
  obtain ⟨_, frontS, frontT, refillCost⟩ := refill_matched left right pub activeS enough
  have sourceEq := congrArg₂ (· + ·) pub.source (congrArg (BitVec.ofNat 64) pub.refillLength)
  have publicStart : SlowPublic (slowRefillStart s) (slowRefillStart t) :=
    ⟨x.advance.source.trans (sourceEq.trans y.advance.source.symm),
      x.advance.context.trans (pub.context.trans y.advance.context.symm),
      x.advance.stack.trans ((congrArg (· - 56#64) pub.stack).trans y.advance.stack.symm)⟩
  have cnt := congrArg BitVec.toNat pub.remainingBlocks
  have xs (i : Nat) (h : i < (refillDirectCount s).toNat) : SlowRound root a (slowRounds (slowRefillStart s) i) := by
    simpa only [BitVec.add_sub_cancel] using x.rounds i h
  have ys (i : Nat) (h : i < (refillDirectCount s).toNat) : SlowRound root b (slowRounds (slowRefillStart t) i) := by
    simpa only [BitVec.add_sub_cancel] using y.rounds i (cnt ▸ h)
  obtain ⟨es, midS, midT, stopPub, loopCost⟩ := slow_rounds_matched publicStart (refillDirectCount s).toNat xs ys
  change UpdateReplay root a _ es (slowRefillStop s) at midS
  rw [cnt] at midT
  change UpdateReplay root b _ es (slowRefillStop t) at midT
  have ls : SlowFinish root a s (slowRefillStop s) (refillResidual s) := by
    simpa only [BitVec.add_sub_cancel] using (left.unaligned_refill_end x).2.2
  have lt : SlowFinish root b t (slowRefillStop t) (refillResidual s) := by
    rw [pub.residual]
    simpa only [BitVec.add_sub_cancel] using (right.unaligned_refill_end y).2.2
  have stopPublic : SlowPublic (slowRefillStop s) (slowRefillStop t) :=
    (congrArg (fun j => SlowPublic (slowRefillStop s) (slowRounds (slowRefillStart t) j)) cnt).mp stopPub
  obtain ⟨_, tailS, tailT, tailCost⟩ := slow_exit_matched ls lt stopPublic
  refine ⟨_, (frontS.append midS).append tailS, (frontT.append midT).append (pub.residual ▸ tailT), ?_⟩
  simp only [List.length_append]
  omega

end Crypto.SHA512Update.X86_64
