import Proofs.SHA512Update.X86PublicFront

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (updateCountWord updateLengthWord)
open Crypto.SHA512Blocks.X86_64 (returned)
open Crypto.SHA512Blocks.X86_64.Caller (tailReturned updateFetch skipBlocks)

theorem tail_site_matched {root a b s t u v m n ex ey du dv count}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t)
    (ls : TailSite (root + 176#64) s u m du count) (lt : TailSite (root + 176#64) t v n dv count)
    (src : s.regs.get .rsi + BitVec.ofNat 64 (m.offset + du) =
      t.regs.get .rsi + BitVec.ofNat 64 (n.offset + dv)) :
    ∃ events, UpdateReplay root a u events (tailReturned u count) ∧
      UpdateReplay root b v events (tailReturned v count) ∧ events.length ≤ 16 * count + 40 := by
  obtain ⟨pl, il, rl⟩ := tail_admission left ls
  obtain ⟨pr, ir, rr⟩ := tail_admission right lt
  exact tail_return_matched pl pr il ir rl rr ls.live lt.live (ls.cursor.trans lt.cursor.symm)
    ⟨ls.source.trans (src.trans lt.source.symm), ls.context.trans (pub.context.trans lt.context.symm),
      ls.stack.trans ((congrArg (· - 56#64) pub.stack).trans lt.stack.symm)⟩

theorem payload_public {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t) {x y : Nat} (same : x = y) :
    s.regs.get .rsi + BitVec.ofNat 64 (m.offset + x) =
      t.regs.get .rsi + BitVec.ofNat 64 (n.offset + y) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← left.offsetWord, ← right.offsetWord]
  exact congrArg₂ (· + ·) pub.source (congrArg (BitVec.ofNat 64) same)

theorem fresh_short_matched {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t) (emptyS : updateCountWord s &&& 127#64 = 0#64)
    (shortS : updateLengthWord s >>> 7 = 0#64) :
    ∃ events, UpdateReplay root a s events (tailReturned (afterGate s) (updateLengthWord s).toNat) ∧
      UpdateReplay root b t events (tailReturned (afterGate t) (updateLengthWord t).toNat) ∧ events.length ≤ 16 * (updateLengthWord s).toNat + 76 := by
  have emptyT : updateCountWord t &&& 127#64 = 0#64 := pub.fill ▸ emptyS
  have shortT : updateLengthWord t >>> 7 = 0#64 := pub.length ▸ shortS
  have len := congrArg BitVec.toNat pub.length
  obtain ⟨_, ps, pt, frontCost⟩ := fresh_prefix_matched left right pub emptyS emptyT
  have lt : TailSite (root + 176#64) t (afterGate t) n 0 (updateLengthWord s).toNat :=
    len.symm ▸ right.fresh_short_tail emptyT shortT
  obtain ⟨_, ls, rt, tailCost⟩ := tail_site_matched left right pub (left.fresh_short_tail emptyS shortS) lt
    (payload_public left right pub rfl)
  refine ⟨_, ps.append ls, pt.append (len ▸ rt), ?_⟩
  simp only [List.length_append]
  omega

theorem fresh_direct_matched {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t) (emptyS : updateCountWord s &&& 127#64 = 0#64)
    (nz : freshBlockCount s ≠ 0#64) :
    ∃ events, UpdateReplay root a s events (tailReturned (freshBlockEnd s) (freshResidual s)) ∧
      UpdateReplay root b t events (tailReturned (freshBlockEnd t) (freshResidual t)) ∧
      events.length ≤ 10008 * (freshBlockCount s).toNat + 16 * freshResidual s + 116 := by
  have emptyT : updateCountWord t &&& 127#64 = 0#64 := pub.fill ▸ emptyS
  have count : freshBlockCount s = freshBlockCount t := congrArg (fun x : Val => x >>> (7 : Nat)) pub.length
  have nzT : freshBlockCount t ≠ 0#64 := count ▸ nz
  obtain ⟨_, ps, pt, frontCost⟩ := fresh_prefix_matched left right pub emptyS emptyT
  have x := left.fresh_direct_plan emptyS nz
  have y := right.fresh_direct_plan emptyT nzT
  have stack := x.stack.trans ((congrArg (· - 56#64) pub.stack).trans y.stack.symm)
  have context := x.context.trans (pub.context.trans y.context.symm)
  have source := x.source.trans (pub.source.trans y.source.symm)
  have rdx := x.count.trans (count.trans y.count.symm)
  have px : DirectPlacement root a (afterGate s) := by simpa only [BitVec.add_sub_cancel] using x.admitted.place
  have py : DirectPlacement root b (afterGate t) := by simpa only [BitVec.add_sub_cancel] using y.admitted.place
  obtain ⟨events, coreS, coreT, coreCost⟩ := direct_compression_matched px py
    stack context source rdx
  have cs : UpdateReplay root a (afterGate s) events (freshBlockEnd s) := by
    simpa only [x.count] using coreS
  have ct : UpdateReplay root b (afterGate t) events (freshBlockEnd t) := by
    simpa only [rdx, y.count] using coreT
  have residual : freshResidual s = freshResidual t := congrArg (fun x : Val => x.toNat % 128) pub.length
  have tailT : TailSite (root + 176#64) t (freshBlockEnd t) n (freshBlockBytes t) (freshResidual s) :=
    residual.symm ▸ right.fresh_direct_tail y
  obtain ⟨_, ls, rt, tailCost⟩ := tail_site_matched left right pub (left.fresh_direct_tail x) tailT
    (payload_public left right pub (congrArg (fun x : Val => 128 * x.toNat) count))
  rw [x.count] at coreCost
  refine ⟨_, (ps.append cs).append ls, (pt.append ct).append (residual ▸ rt), ?_⟩
  simp only [List.length_append]
  omega

theorem refill_public {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t) (activeS : updateCountWord s &&& 127#64 ≠ 0#64)
    (activeT : updateCountWord t &&& 127#64 ≠ 0#64) :
    SlowPublic (afterSkip s) (afterSkip t) ∧ (afterSkip s).regs.get .r13 = (afterSkip t).regs.get .r13 := by
  have x := left.refill_entry activeS
  have y := right.refill_entry activeT
  exact ⟨⟨x.source.trans (pub.source.trans y.source.symm), x.context.trans (pub.context.trans y.context.symm),
    x.stack.trans ((congrArg (· - 56#64) pub.stack).trans y.stack.symm)⟩, x.fill.trans (pub.fill.trans y.fill.symm)⟩

theorem partial_refill_matched {root a b s t m n ex ey}
    (left : CallerMemory (root + 176#64) a s m ex) (right : CallerMemory (root + 176#64) b t n ey)
    (pub : PublicEntry s t) (activeS : updateCountWord s &&& 127#64 ≠ 0#64)
    (shortS : fillCount s + (updateLengthWord s).toNat < 128) :
    ∃ events, UpdateReplay root a s events (finish (refillGateDone (afterSkip s) (refillCount s))) ∧
      UpdateReplay root b t events (finish (refillGateDone (afterSkip t) (refillCount t))) ∧
      events.length ≤ 16 * refillCount s + 88 := by
  have activeT : updateCountWord t &&& 127#64 ≠ 0#64 := pub.fill ▸ activeS
  have shortT : fillCount t + (updateLengthWord t).toNat < 128 := by
    simpa only [fillCount, pub.fill, pub.length] using shortS
  obtain ⟨_, ps, pt, frontCost⟩ := prefix_matched left right pub
  obtain ⟨same, fill⟩ := refill_public left right pub activeS activeT
  have l := left.partial_refill_plan activeS shortS
  have r : PartialRefill root b t (afterSkip t) (refillCount s) := by
    rw [pub.refillLength]
    simpa only [BitVec.add_sub_cancel] using right.partial_refill_plan activeT shortT
  have l' : PartialRefill root a s (afterSkip s) (refillCount s) := by
    simpa only [BitVec.add_sub_cancel] using l
  obtain ⟨_, ls, rt, tailCost, _⟩ := partial_refill_returns l' r same.source same.context same.stack fill
  refine ⟨_, ps.append ls, pt.append (pub.refillLength ▸ rt), ?_⟩
  simp only [List.length_append]
  omega

end Crypto.SHA512Update.X86_64
