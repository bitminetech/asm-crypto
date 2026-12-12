import Proofs.SHA512Update.ARM64PublicResume

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64 (returned)
open Crypto.SHA512Blocks.ARM64.Caller (direct_effect fullEntry OrdinaryABI UpdateTailGrants updateReturned)
open Crypto.SHA512OneShot.ARM64 (updateBlockGate_effect_at)

theorem PublicEntry.remaining {base s t m n ex ey}
    (pub : PublicEntry s t) (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) :
    m.bytes.size - refillCount s = n.bytes.size - refillCount t := by
  rw [← a.payload_count, ← b.payload_count, pub.length, refill_count_matched pub]

theorem alignment_read (s : Arm64.State) (r : Arm64.Reg) :
    (runDecoded alignmentGate s).readReg64 r = s.readReg64 r := by
  unfold Arm64.State.readReg64
  rw [(alignment_effect s).2.1, (alignment_effect s).2.2.1]

def alignedOutput (s : Arm64.State) (size : Nat) :=
  let k := refillCount s
  if refillDirectCount s = 0#64 then updateReturned (refillDirectCall s k) (size - k)
  else updateReturned (refillDirectReturned s) ((size - k) % 128)

set_option maxRecDepth 8192 in
theorem aligned_matched_both {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (ascope : ScopedPermissions (updateScope base s ex) s.mem)
    (bscope : ScopedPermissions (updateScope base t ey) t.mem)
    (active : fill s ≠ 0#64) (complete : 128 ≤ (fill s).toNat + (messageCount s).toNat)
    (aligned : (refillAlignedState s (refillCount s)).readReg64 .x20 &&& 7#64 = 0#64) :
    ∃ outS outT events, LinkedReplay s events outS ∧ LinkedReplay t events outT ∧
      OrdinaryABI s outS ∧ OrdinaryABI t outT ∧ events.length ≤ 18000 * m.bytes.size + 18000 ∧
      outS = alignedOutput s m.bytes.size ∧
      outT = alignedOutput t n.bytes.size := by
  have activeT : fill t ≠ 0#64 := by rw [← pub.filled]; exact active
  have completeT : 128 ≤ (fill t).toNat + (messageCount t).toNat := by rw [← pub.filled, ← pub.length]; exact complete
  obtain ⟨_, rs, rt, same, aPC, bPC, aLive, bLive, aCode, bCode, resumeCost⟩ := refill_resume_matched a b pub active complete
  let u := refillDirectGate s (refillCount s)
  let v := refillDirectGate t (refillCount t)
  let x := refillDirectCall s (refillCount s)
  let y := refillDirectCall t (refillCount t)
  have alignedT : (refillAlignedState t (refillCount t)).readReg64 .x20 &&& 7#64 = 0#64 := by
    rw [← same.source]; exact aligned
  obtain ⟨_, alignedS, alignedTPath, alignCost⟩ := alignment_matched aPC bPC aLive bLive aCode bCode same.stack same.source
  have pa := full_refill_place_from_regions a.opening a.descriptor a.updateMemory a.updateImage active complete
  have pb := full_refill_place_from_regions b.opening b.descriptor b.updateMemory b.updateImage activeT completeT
  obtain ⟨_, atU, liveU, codeU⟩ := full_refill_direct_gate a.opening a.descriptor pa aligned
  obtain ⟨_, atV, liveV, codeV⟩ := full_refill_direct_gate b.opening b.descriptor pb alignedT
  have read (r : Arm64.Reg) (h : (refillAlignedState s (refillCount s)).readReg64 r =
      (refillAlignedState t (refillCount t)).readReg64 r) : u.readReg64 r = v.readReg64 r :=
    (alignment_read _ r).trans (h.trans (alignment_read _ r).symm)
  have stack : u.sp = v.sp := (alignment_effect _).2.2.1.trans (same.stack.trans (alignment_effect _).2.2.1.symm)
  have remaining := read .x21 same.remaining
  have count : refillDirectCount s = refillDirectCount t := congrArg (fun q : Word => q >>> 7) remaining
  obtain ⟨_, bs, bt, blockCost⟩ := blocks_matched atU atV liveU liveV codeU codeV stack remaining
  have left := (rs.append alignedS).append bs
  have right := (rt.append alignedTPath).append bt
  have viewS := aligned_refill_view a active complete aligned
  have viewT := aligned_refill_view b activeT completeT alignedT
  have f := updateBlockGate_effect_at u 28#64
  have g := updateBlockGate_effect_at v 28#64
  have cs := bs.keepsCode codeU
  have ct := bt.keepsCode codeV
  have ls := f.status.trans liveU
  have lt := g.status.trans liveV
  have sp := f.stack.trans (stack.trans g.stack.symm)
  have src := f.source.trans ((read .x20 same.source).trans g.source.symm)
  have ctx := f.context.trans ((read .x19 same.context).trans g.context.symm)
  have len : (u.readReg64 .x21).toNat = m.bytes.size - refillCount s :=
    (congrArg BitVec.toNat f.length).symm.trans viewS.remaining
  have dataSize : refillCount s ≤ m.bytes.size := (refillCount_fits s).trans_eq a.payload_count
  by_cases no : refillDirectCount s = 0#64
  · have noT := count.symm.trans no
    have atX := viewS.cursor
    have atY := viewT.cursor
    rw [if_pos no] at atX
    rw [if_pos noT] at atY
    have hs := aligned_refill_short_tail_admission a active complete aligned no
    have ht := aligned_refill_short_tail_admission b activeT completeT alignedT noT
    have ht' : UpdateTailGrants t y (m.bytes.size - refillCount s) :=
      (congrArg (UpdateTailGrants t y) (pub.remaining a b)).mpr ht
    obtain ⟨_, fs, ft, tailCost⟩ := tail_matched hs ht' atX atY cs ct ls lt a.live b.live pub.stack pub.link sp src ctx
    refine ⟨_, _, _, left.append fs, right.append ft, (tail_returns hs atX cs ls a.live).abi,
      (tail_returns ht' atY ct lt b.live).abi, ?_, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp only [alignedOutput, if_pos no]
    · simp only [alignedOutput, if_pos noT, ← pub.remaining a b, y]
  · have noT : refillDirectCount t ≠ 0#64 := by rw [← count]; exact no
    have atX := viewS.cursor
    have atY := viewT.cursor
    rw [if_neg no] at atX
    rw [if_neg noT] at atY
    obtain ⟨ax, wx, gx⟩ := aligned_refill_direct_admission a ascope active complete aligned
    obtain ⟨ay, wy, gy⟩ := aligned_refill_direct_admission b bscope activeT completeT alignedT
    obtain ⟨_, ds, dt, _, _, coreCost⟩ := direct_matched atX atY ls lt cs ct sp ctx src
      (viewS.blockCount.trans (count.trans viewT.blockCount.symm)) ax ay wx wy gx gy
    change LinkedReplay x _ (returned (fullEntry x) (x.readReg64 .x2).toNat) at ds
    change LinkedReplay y _ (returned (fullEntry y) (x.readReg64 .x2).toNat) at dt
    rw [viewS.blockCount] at ds dt coreCost
    have dt' : LinkedReplay y _ (refillDirectReturned t) := (congrArg BitVec.toNat count) ▸ dt
    obtain ⟨_, xs, ps, liveS, codeS, ctxS, srcS, _⟩ :=
      full_refill_direct_core a.opening a.descriptor pa aligned no ax wx gx
    obtain ⟨_, xt, pt, liveT, codeT, ctxT, srcT, _⟩ :=
      full_refill_direct_core b.opening b.descriptor pb alignedT noT ay wy gy
    have ads := aligned_refill_tail_view a ascope active complete aligned no
    have adt := aligned_refill_tail_view b bscope activeT completeT alignedT noT
    obtain ⟨_, adsPath⟩ := ads.path
    obtain ⟨_, adtPath⟩ := adt.path
    have gs := tail_admission a adsPath ads.tail
    have gt := tail_admission b adtPath adt.tail
    have gt' : UpdateTailGrants t (refillDirectReturned t) ((m.bytes.size - refillCount s) % 128) :=
      (congrArg (UpdateTailGrants t (refillDirectReturned t)) (congrArg (· % 128) (pub.remaining a b))).mpr gt
    have source := srcS.trans ((congrArg₂ (fun p q : Word => p + (q <<< 7)) (read .x20 same.source) count).trans srcT.symm)
    have stackOut := xs.stack.trans ((direct_effect x atX ax wx).stack.trans
      (sp.trans ((direct_effect y atY ay wy).stack.symm.trans xt.stack.symm)))
    obtain ⟨_, fs, ft, tailCost⟩ := tail_matched gs gt' ps pt codeS codeT liveS liveT a.live b.live pub.stack pub.link
      stackOut source (ctxS.trans ((read .x19 same.context).trans ctxT.symm))
    refine ⟨_, _, _, (left.append ds).append fs, (right.append dt').append ft,
      (tail_returns gs ps codeS liveS a.live).abi, (tail_returns gt' pt codeT liveT b.live).abi, ?_, ?_, ?_⟩
    · simp only [List.length_append]
      have q : (refillDirectCount s).toNat ≤ m.bytes.size := by
        change (u.readReg64 .x21 >>> 7).toNat ≤ m.bytes.size
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, len]
        exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      change _ ≤ 16000 * (refillDirectCount s).toNat + 20 at coreCost
      have tiny : (m.bytes.size - refillCount s) % 128 < 128 := Nat.mod_lt _ (by decide)
      omega
    · simp only [alignedOutput, if_neg no]
    · simp only [alignedOutput, if_neg noT, ← pub.remaining a b]

theorem aligned_matched {base s t m n ex ey}
    (a : CallerMemory base s m ex) (b : CallerMemory base t n ey) (pub : PublicEntry s t)
    (ascope : ScopedPermissions (updateScope base s ex) s.mem)
    (bscope : ScopedPermissions (updateScope base t ey) t.mem)
    (active : fill s ≠ 0#64) (complete : 128 ≤ (fill s).toNat + (messageCount s).toNat)
    (aligned : (refillAlignedState s (refillCount s)).readReg64 .x20 &&& 7#64 = 0#64) :
    ∃ outS outT events, LinkedReplay s events outS ∧ LinkedReplay t events outT ∧
      OrdinaryABI s outS ∧ OrdinaryABI t outT ∧ events.length ≤ 18000 * m.bytes.size + 18000 ∧
      outS = alignedOutput s m.bytes.size := by
  obtain ⟨o, p, events, left, right, abiL, abiR, cost, shapeL, _⟩ :=
    aligned_matched_both a b pub ascope bscope active complete aligned
  exact ⟨o, p, events, left, right, abiL, abiR, cost, shapeL⟩

end Crypto.SHA512Update.ARM64
