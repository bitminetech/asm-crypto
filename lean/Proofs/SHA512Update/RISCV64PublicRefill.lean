import Proofs.SHA512Update.RISCV64PublicPaths

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath execute)
open Crypto.SHA512Block.RISCV64 (seedUpdateInput)
open Crypto.SHA512Blocks.RISCV64 (returned)
open Crypto.SHA512Blocks.RISCV64.Caller (tailReturned gateEffect skipBlocksCode)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)
open Crypto.SHA512Update.ARM64 (readInput)

theorem refill_matched {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (active : fill s ≠ 0#64) (enough : 128 ≤ (fill s).toNat + m.bytes.size) :
    ∃ events, BorrowedSailTrace (updateScope base s ex).protected s events (filledStage s) ∧
      BorrowedSailTrace (updateScope base t ey).protected t events (filledStage t) ∧
      PublicFlow slowKnown (filledStage s) (filledStage t) ∧ events.length ≤ 32 * refillCount s + 16632 := by
  have activeT : fill t ≠ 0#64 := pub.filled ▸ active
  have enoughT : 128 ≤ (fill t).toNat + n.bytes.size := by
    simpa only [pub.filled, pub.messageBytes left right] using enough
  have leftPlan := left.filled_result active enough
  have rightPlan := right.filled_result activeT enoughT
  have refill := pub.refillLength left right
  have planT : FullRefill base (described t) (refillCount s) := refill.symm ▸ rightPlan.plan
  obtain ⟨_, ps, pt, preCost⟩ := prefix_matched left right pub
  obtain ⟨events, ls, lt, fillCost⟩ := full_refill_matched leftPlan.plan planT
    (left.permissions.preserved ps.permissions) (right.permissions.preserved pt.permissions) (refill_public left right pub)
  have payload := pub.payload left right refill
  have pc : (filledStage s).pc = (filledStage t).pc := by rw [leftPlan.pc, rightPlan.pc, payload]
  have len : (filledStage s).reg 18#5 = (filledStage t).reg 18#5 := by
    apply BitVec.eq_of_toNat_eq
    rw [leftPlan.remaining, rightPlan.remaining, pub.messageBytes left right, refill]
  have tPath : BorrowedSailTrace (updateScope base t ey).protected (described t) events (refillAligned (described t) (refillCount t)) :=
    (congrArg (fun j => BorrowedSailTrace (updateScope base t ey).protected (described t) events (refillAligned (described t) j)) refill).mp lt
  refine ⟨_, ps.append ls, pt.append tPath, slow_public pc ?_ ?_ ?_ len, ?_⟩
  · exact leftPlan.frame.trans ((congrArg (· - 112#64) pub.stack).trans rightPlan.frame.symm)
  · exact leftPlan.context.trans (pub.context.trans rightPlan.context.symm)
  · exact leftPlan.source.trans (payload.trans rightPlan.source.symm)
  · simp only [List.length_append]
    omega

private theorem filled_count_public {s t} (pub : PublicFlow slowKnown (filledStage s) (filledStage t)) :
    filledCount s = filledCount t :=
  congrArg (fun x : Addr => x >>> (7 : Nat)) (pub.regs 18 (by decide))

private theorem filled_residual_public {s t} (pub : PublicFlow slowKnown (filledStage s) (filledStage t)) :
    filledResidual s = filledResidual t :=
  congrArg (fun x : Addr => x.toNat % 128) (pub.regs 18 (by decide))

private theorem alignment_argument {base s t m n ex ey} (left : CallerMemory base s m ex)
    (right : CallerMemory base t n ey) (pub : PublicEntry s t) :
    (s.reg 11#5 + BitVec.ofNat 64 (m.offset + refillCount s)) &&& 7#64 =
      (t.reg 11#5 + BitVec.ofNat 64 (n.offset + refillCount t)) &&& 7#64 :=
  congrArg (· &&& 7#64) (pub.payload left right (pub.refillLength left right))

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency true in
theorem aligned_refill_matched {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (active : fill s ≠ 0#64) (enough : 128 ≤ (fill s).toNat + m.bytes.size)
    (aligned : (s.reg 11#5 + BitVec.ofNat 64 (m.offset + refillCount s)) &&& 7#64 = 0#64)
    (fitS : (readInput s.mem (s.reg 10#5)).count.toNat + m.bytes.size < 2^64)
    (fitT : (readInput t.mem (t.reg 10#5)).count.toNat + n.bytes.size < 2^64) :
    ∃ events, BorrowedSailTrace (updateScope base s ex).protected s events (tailReturned (alignedEnd s) (filledResidual s)) ∧
      BorrowedSailTrace (updateScope base t ey).protected t events (tailReturned (alignedEnd t) (filledResidual t)) ∧
      events.length ≤ 32 * refillCount s + 16400 * (filledCount s).toNat + 32 * filledResidual s + 16800 := by
  have activeT : fill t ≠ 0#64 := pub.filled ▸ active
  have enoughT : 128 ≤ (fill t).toNat + n.bytes.size := by
    simpa only [pub.filled, pub.messageBytes left right] using enough
  have alignedT := (alignment_argument left right pub).symm.trans aligned
  have l := (left.aligned_result_with_admission active enough aligned fitS).1
  have r := (right.aligned_result_with_admission activeT enoughT alignedT fitT).1
  obtain ⟨_, fs, ft, same, fillCost⟩ := refill_matched left right pub active enough
  obtain ⟨_, gs, gt, gateCost⟩ := skip_blocks_matched l.gate r.gate
    (left.permissions.preserved fs.permissions) (right.permissions.preserved ft.permissions)
    same.pc (same.regs 18 (by decide))
  have ps := fs.append gs
  have pt := ft.append gt
  have bc := filled_count_public same
  have es := gateEffect (filledStage s)
  have et := gateEffect (filledStage t)
  have stageTrace : ∃ events, BorrowedSailTrace (updateScope base s ex).protected s events (alignedEnd s) ∧
      BorrowedSailTrace (updateScope base t ey).protected t events (alignedEnd t) ∧
      events.length ≤ 32 * refillCount s + 16400 * (filledCount s).toNat + 16752 := by
    have small : skipBlocksCode.length ≤ 8 := by decide +kernel
    by_cases zero : filledCount s = 0#64
    · have zeroT : filledCount t = 0#64 := bc ▸ zero
      exact ⟨_, by simpa only [alignedEnd, if_pos zero] using ps,
        by simpa only [alignedEnd, if_pos zeroT] using pt, by
          simp only [List.length_append, gateCost]
          omega⟩
    · have nzT : filledCount t ≠ 0#64 := bc ▸ zero
      obtain ⟨ds⟩ := l.dispatch zero
      obtain ⟨dt⟩ := r.dispatch nzT
      obtain ⟨numS, _, ctxS, srcS, spS, _, pcS⟩ := es
      obtain ⟨numT, _, ctxT, srcT, spT, _, pcT⟩ := et
      change (progressedGate s).reg 12#5 = filledCount s at numS
      change (progressedGate t).reg 12#5 = filledCount t at numT
      have remain : (filledStage s).reg 18#5 = (filledStage t).reg 18#5 := same.regs 18 (by decide)
      have pc : (progressedGate s).pc = (progressedGate t).pc := by
        change (execute skipBlocksCode (filledStage s)).pc = (execute skipBlocksCode (filledStage t)).pc
        rw [pcS, pcT, same.pc, remain]
      have number := numS.trans (bc.trans numT.symm)
      have flow := direct_public pc (spS.trans ((same.regs 2 (by decide)).trans spT.symm))
        (ctxS.trans ((same.regs 8 (by decide)).trans ctxT.symm))
        (srcS.trans ((same.regs 9 (by decide)).trans srcT.symm)) number
      obtain ⟨events, rs, rt, coreCost⟩ := direct_compression_matched ds dt
        (left.permissions.preserved ps.permissions) (right.permissions.preserved pt.permissions) flow
      have ls : BorrowedSailTrace (updateScope base s ex).protected (progressedGate s) events (alignedEnd s) := by
        simpa only [alignedEnd, if_neg zero, numS] using rs
      have lt : BorrowedSailTrace (updateScope base t ey).protected (progressedGate t) events (alignedEnd t) := by
        simpa only [alignedEnd, if_neg nzT, number, numT] using rt
      rw [numS] at coreCost
      change events.length ≤ 16400 * (filledCount s).toNat + 71 at coreCost
      refine ⟨_, ps.append ls, pt.append lt, ?_⟩
      simp only [List.length_append, gateCost]
      omega
  obtain ⟨_, bs, bt, stageCost⟩ := stageTrace
  have residual := filled_residual_public same
  have tailT : TailSite base t (alignedEnd t) n (refillCount t + filledBytes t) (filledResidual s) :=
    residual.symm ▸ r.tail
  have offset : refillCount s + filledBytes s = refillCount t + filledBytes t := by
    simp only [filledBytes, pub.refillLength left right, bc]
  have len := l.length.trans ((same.regs 18 (by decide)).trans r.length.symm)
  obtain ⟨events, xs, yt, tailCost⟩ := tail_site_matched left right pub l.tail tailT bs bt (pub.payload left right offset) len
  exact ⟨events, xs, residual ▸ yt, by omega⟩

theorem unaligned_refill_matched {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (active : fill s ≠ 0#64) (enough : 128 ≤ (fill s).toNat + m.bytes.size)
    (unaligned : (s.reg 11#5 + BitVec.ofNat 64 (m.offset + refillCount s)) &&& 7#64 ≠ 0#64)
    (fitS : (readInput s.mem (s.reg 10#5)).count.toNat + m.bytes.size < 2^64)
    (fitT : (readInput t.mem (t.reg 10#5)).count.toNat + n.bytes.size < 2^64) :
    ∃ events, BorrowedSailTrace (updateScope base s ex).protected s events (tailReturned (unalignedEnd s) (filledResidual s)) ∧
      BorrowedSailTrace (updateScope base t ey).protected t events (tailReturned (unalignedEnd t) (filledResidual t)) ∧
      events.length ≤ 32 * refillCount s + 19000 * (filledCount s).toNat + 32 * filledResidual s + 16800 := by
  have activeT : fill t ≠ 0#64 := pub.filled ▸ active
  have enoughT : 128 ≤ (fill t).toNat + n.bytes.size := by
    simpa only [pub.filled, pub.messageBytes left right] using enough
  have unalignedT := (alignment_argument left right pub) ▸ unaligned
  have l := (left.unaligned_result_with_admission active enough unaligned fitS).1
  have r := (right.unaligned_result_with_admission activeT enoughT unalignedT fitT).1
  obtain ⟨_, fs, ft, same, fillCost⟩ := refill_matched left right pub active enough
  have bc := filled_count_public same
  let qs := (filledCount s).toNat
  let qt := (filledCount t).toNat
  have cnt : qs = qt := congrArg BitVec.toNat bc
  obtain ⟨rs, _, _⟩ := left.slow_rounds_admission active enough unaligned qs (Nat.le_refl _)
  obtain ⟨rt, _, _⟩ := right.slow_rounds_admission activeT enoughT unalignedT qt (Nat.le_refl _)
  obtain ⟨events, ms, mt, publicStop, loopCost⟩ := slow_rounds_matched qs rs (fun i h => rt i (cnt ▸ h))
    (left.permissions.preserved fs.permissions) (right.permissions.preserved ft.permissions) same
  have midT : BorrowedSailTrace (updateScope base t ey).protected (filledStage t) events (slowRounds (filledStage t) qt) :=
    cnt ▸ mt
  have stop : PublicFlow slowKnown (slowRounds (filledStage s) qs) (slowRounds (filledStage t) qt) :=
    (congrArg (fun k => PublicFlow slowKnown (slowRounds (filledStage s) qs) (slowRounds (filledStage t) k)) cnt).mp publicStop
  have ps := fs.append ms
  have pt := ft.append midT
  let known := (publicPath slowGate slowKnown).getD []
  have flow : publicPath slowGate slowKnown = some known := by decide +kernel
  have knownLength : (18 : Crypto.RISCV64.Reg) ∈ known := by decide +kernel
  obtain ⟨_, gs, gt, exit, gateCost⟩ := borrowedSegment_matchedPublic_count l.gate r.gate
    (left.permissions.preserved ps.permissions) (right.permissions.preserved pt.permissions)
    slowGate_checked.1 slowGate_checked.2 slowGate_decode flow stop
  have residual := filled_residual_public same
  have tailT : TailSite base t (unalignedEnd t) n (refillCount t + filledBytes t) (filledResidual s) :=
    residual.symm ▸ r.tail
  have offset : refillCount s + filledBytes s = refillCount t + filledBytes t := by
    simp only [filledBytes, pub.refillLength left right, bc]
  obtain ⟨es, xs, yt, tailCost⟩ := tail_site_matched left right pub l.tail tailT (ps.append gs) (pt.append gt)
    (pub.payload left right offset) (exit.regs 18 knownLength)
  simp only [List.length_append, gateCost] at tailCost
  have small : slowGate.length ≤ 120 := by decide +kernel
  change _ ≤ 19000 * (filledCount s).toNat at loopCost
  exact ⟨es, xs, residual ▸ yt, by omega⟩

end Crypto.SHA512Update.RISCV64
