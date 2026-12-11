import Proofs.SHA512Update.RISCV64PublicFront

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.SHA512Block.RISCV64 (seedUpdateInput)
open Crypto.SHA512Blocks.RISCV64 (returned)
open Crypto.SHA512Blocks.RISCV64.Caller (tailEnd tailReturned gateEffect)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)

theorem PublicEntry.payload {base s t m n ex ey}
    (pub : PublicEntry s t) (left : CallerMemory base s m ex) (right : CallerMemory base t n ey)
    {x y : Nat} (same : x = y) :
    s.reg 11#5 + BitVec.ofNat 64 (m.offset + x) = t.reg 11#5 + BitVec.ofNat 64 (n.offset + y) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc,
    ← left.payload_source, ← right.payload_source]
  exact congrArg₂ (· + ·) pub.source (congrArg (BitVec.ofNat 64) same)

theorem PublicEntry.refillLength {base s t m n ex ey}
    (pub : PublicEntry s t) (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) :
    refillCount s = refillCount t := by
  simp only [left.refill_counts, right.refill_counts, pub.filled, pub.length]

theorem PublicEntry.messageBytes {base s t m n ex ey}
    (pub : PublicEntry s t) (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) :
    m.bytes.size = n.bytes.size :=
  left.payload_count.symm.trans ((congrArg BitVec.toNat pub.length).trans right.payload_count)

theorem slow_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5)
    (ctx : s.reg 8#5 = t.reg 8#5) (src : s.reg 9#5 = t.reg 9#5) (len : s.reg 18#5 = t.reg 18#5) :
    PublicFlow slowKnown s t := by
  refine ⟨pc, fun r h => ?_⟩
  simp only [slowKnown, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact stack
  · exact ctx
  · exact src
  · exact len

theorem tail_site_matched {base s t u v m n ex ey x y count before}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (ls : TailSite base s u m x count) (lt : TailSite base t v n y count)
    (ps : BorrowedSailTrace (updateScope base s ex).protected s before u)
    (pt : BorrowedSailTrace (updateScope base t ey).protected t before v)
    (src : s.reg 11#5 + BitVec.ofNat 64 (m.offset + x) = t.reg 11#5 + BitVec.ofNat 64 (n.offset + y))
    (len : u.reg 18#5 = v.reg 18#5) :
    ∃ events, BorrowedSailTrace (updateScope base s ex).protected s events (tailReturned u count) ∧
      BorrowedSailTrace (updateScope base t ey).protected t events (tailReturned v count) ∧ events.length ≤ before.length + 32 * count + 48 := by
  have xs := left.tail_admission ls ps
  have yt := right.tail_admission lt pt
  have stack : u.reg 2#5 = v.reg 2#5 := ls.stack.trans ((congrArg (· - 112#64) pub.stack).trans lt.stack.symm)
  have flow := slow_public (ls.pc.trans lt.pc.symm) stack (ls.context.trans (pub.context.trans lt.context.symm))
    (ls.payload.trans (src.trans lt.payload.symm)) len
  have closeS : ReturnPlacement s (tailEnd u count) :=
    ⟨xs.plan.status, xs.plan.restore, xs.stack, left.returnEven, xs.saved⟩
  have closeT : ReturnPlacement t (tailEnd v count) :=
    ⟨yt.plan.status, yt.plan.restore, yt.stack, right.returnEven, yt.saved⟩
  have pc := xs.cursor.trans ((congrArg (· + 28#64) flow.pc).trans yt.cursor.symm)
  obtain ⟨_, tailS, tailT, retCost⟩ := tail_return_matched xs.plan yt.plan closeS closeT
    (left.permissions.preserved ps.permissions) (right.permissions.preserved pt.permissions)
    flow (xs.stack.trans ls.stack.symm) (yt.stack.trans lt.stack.symm) pc
  refine ⟨_, ps.append tailS, pt.append tailT, ?_⟩
  simp only [List.length_append]
  omega

private theorem CallerMemory.fresh_short_site {base s message extent}
    (c : CallerMemory base s message extent) (fresh : fill s = 0#64) (short : freshCount s = 0#64) :
    TailSite base s (afterGate s) message 0 (messageCount s).toNat := by
  let n := (messageCount s).toNat
  have size : n = message.bytes.size := c.payload_count
  have small : n < 128 := by
    have h := congrArg BitVec.toNat short
    rw [freshCount_nat] at h
    change n / 128 = 0 at h
    omega
  obtain ⟨_, cursor, stack, context, src, length, _⟩ :=
    gate_from_fresh (scope := updateScope base s extent) c.opening fresh (c.fresh_gate_admission fresh)
  have mem : (afterGate s).mem = (described s).mem := (gateEffect (described s)).2.2.2.2.2.1
  refine ⟨cursor.trans (congrArg (base + ·) (if_pos short)), context, stack, ?_, ?_,
    by simpa only [Nat.zero_add] using size.le, small, ?_⟩
  · rw [Nat.add_zero]
    exact src.trans c.payload_source
  · apply BitVec.eq_of_toNat_eq
    rw [length, BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  · intro i
    rw [mem, stack]
    exact c.saved_word i

theorem fresh_short_matched {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (fresh : fill s = 0#64) (short : freshCount s = 0#64) :
    ∃ events, BorrowedSailTrace (updateScope base s ex).protected s events (tailReturned (afterGate s) (messageCount s).toNat) ∧
      BorrowedSailTrace (updateScope base t ey).protected t events (tailReturned (afterGate t) (messageCount t).toNat) ∧
      events.length ≤ 32 * (messageCount s).toNat + 84 := by
  have freshT : fill t = 0#64 := pub.filled ▸ fresh
  have shortT : freshCount t = 0#64 := by simpa only [freshCount, pub.length] using short
  obtain ⟨_, ps, pt, prefixCost⟩ := fresh_prefix_matched left right pub fresh freshT
  obtain ⟨_, _, _, _, _, xl, _⟩ := gate_from_fresh (scope := updateScope base s ex) left.opening fresh (left.fresh_gate_admission fresh)
  obtain ⟨_, _, _, _, _, yl, _⟩ := gate_from_fresh (scope := updateScope base t ey) right.opening freshT (right.fresh_gate_admission freshT)
  have same := congrArg BitVec.toNat pub.length
  have lt : TailSite base t (afterGate t) n 0 (messageCount s).toNat := same.symm ▸ right.fresh_short_site freshT shortT
  obtain ⟨events, xs, yt, tailCost⟩ := tail_site_matched left right pub (left.fresh_short_site fresh short) lt ps pt
    (pub.payload left right rfl) (xl.trans (pub.length.trans yl.symm))
  exact ⟨events, xs, same ▸ yt, by omega⟩

theorem refill_public {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey)
    (pub : PublicEntry s t) :
    PublicFlow refillKnown (described s) (described t) := by
  have x := (described_replays (scope := updateScope base s ex) left.opening).2
  have y := (described_replays (scope := updateScope base t ey) right.opening).2
  refine ⟨by rw [x.cursor, y.cursor, pub.filled], ?_⟩
  intro r hit
  simp only [refillKnown, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact x.stack.trans ((congrArg (· - 112#64) pub.stack).trans y.stack.symm)
  · exact x.context.trans (pub.context.trans y.context.symm)
  · exact x.source.trans (pub.source.trans y.source.symm)
  · exact x.remaining.trans (pub.length.trans y.remaining.symm)
  · exact x.filled.trans (pub.filled.trans y.filled.symm)

theorem partial_refill_matched {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (active : fill s ≠ 0#64) (short : (fill s).toNat + m.bytes.size < 128) :
    ∃ events, BorrowedSailTrace (updateScope base s ex).protected s events (finish (afterRefill s)) ∧
      BorrowedSailTrace (updateScope base t ey).protected t events (finish (afterRefill t)) ∧ events.length ≤ 32 * refillCount s + 112 := by
  have activeT : fill t ≠ 0#64 := pub.filled ▸ active
  have shortT : (fill t).toNat + n.bytes.size < 128 := by
    simpa only [pub.filled, pub.messageBytes left right] using short
  have count := pub.refillLength left right
  have planT : RefillPlan base (described t) (refillCount s) := count.symm ▸ right.refill_plan activeT
  obtain ⟨_, ps, pt, prefixCost⟩ := prefix_matched left right pub
  obtain ⟨_, xs, yt, copyCost⟩ := refill_routed_matched (left.refill_plan active) planT
    (left.permissions.preserved ps.permissions) (right.permissions.preserved pt.permissions) (refill_public left right pub)
  have ss := ps.append xs
  have tt := pt.append (count ▸ yt)
  have x := left.refill_result active
  have y := right.refill_result activeT
  have shortS' : (fill s).toNat + refillCount s < 128 := by have := x.takeFit; omega
  have shortT' : (fill t).toNat + refillCount t < 128 := by have := y.takeFit; omega
  have pcS := x.pc.trans (congrArg (base + ·) (if_pos shortS'))
  have pcT := y.pc.trans (congrArg (base + ·) (if_pos shortT'))
  have l := left.return_admission ss pcS x.frame x.saved
  have r := right.return_admission tt pcT y.frame y.saved
  have flow : PublicFlow [0, 2] (afterRefill s) (afterRefill t) := by
    refine ⟨pcS.trans pcT.symm, fun r h => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact x.frame.trans ((congrArg (· - 112#64) pub.stack).trans y.frame.symm)
  obtain ⟨_, ls, lt, retCost⟩ := return_matched l r (left.permissions.preserved ss.permissions)
    (right.permissions.preserved tt.permissions) flow
  refine ⟨_, ss.append ls, tt.append lt, ?_⟩
  simp only [List.length_append]
  omega


theorem direct_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5)
    (context : s.reg 8#5 = t.reg 8#5) (source : s.reg 9#5 = t.reg 9#5) (count : s.reg 12#5 = t.reg 12#5) :
    PublicFlow [0, 2, 8, 9, 12] s t := by
  refine ⟨pc, fun r h => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact stack
  · exact context
  · exact source
  · exact count

theorem direct_held_length {s : CPU} (d : DirectPlacement s) :
    (returned (directTarget s) (s.reg 12#5).toNat).reg 18#5 = s.reg 18#5 :=
  (d.core.abi.saved 3).trans ((direct_call_keep (directPrepared s)).2.1.trans (direct_buffers_keep s).2.1)

theorem fresh_direct_matched {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (fresh : fill s = 0#64) (active : freshCount s ≠ 0#64) :
    ∃ events, BorrowedSailTrace (updateScope base s ex).protected s events (tailReturned (freshEnd s) (freshResidual s)) ∧
      BorrowedSailTrace (updateScope base t ey).protected t events (tailReturned (freshEnd t) (freshResidual t)) ∧
      events.length ≤ 16400 * (freshCount s).toNat + 32 * freshResidual s + 155 := by
  have freshT : fill t = 0#64 := pub.filled ▸ fresh
  have count : freshCount s = freshCount t := by simp only [freshCount, pub.length]
  have activeT : freshCount t ≠ 0#64 := count ▸ active
  obtain ⟨_, ps, pt, prefixCost⟩ := fresh_prefix_matched left right pub fresh freshT
  have x := left.fresh_direct fresh active
  have y := right.fresh_direct freshT activeT
  obtain ⟨_, pcS, stackS, ctxS, srcS, lenS, numS⟩ :=
    gate_from_fresh (scope := updateScope base s ex) left.opening fresh (left.fresh_gate_admission fresh)
  obtain ⟨_, pcT, stackT, ctxT, srcT, lenT, numT⟩ :=
    gate_from_fresh (scope := updateScope base t ey) right.opening freshT (right.fresh_gate_admission freshT)
  have position : (afterGate s).pc = (afterGate t).pc := by rw [pcS, pcT, pub.length]
  have number := numS.trans (count.trans numT.symm)
  have flow := direct_public position (stackS.trans ((congrArg (· - 112#64) pub.stack).trans stackT.symm))
    (ctxS.trans (pub.context.trans ctxT.symm)) (srcS.trans (pub.source.trans srcT.symm)) number
  obtain ⟨events, ls, lt, coreCost⟩ := direct_compression_matched x.dispatch y.dispatch
    (left.permissions.preserved ps.permissions) (right.permissions.preserved pt.permissions) flow
  have xPath : BorrowedSailTrace (updateScope base s ex).protected (afterGate s) events (freshEnd s) := by
    simpa only [numS] using ls
  have yPath : BorrowedSailTrace (updateScope base t ey).protected (afterGate t) events (freshEnd t) := by
    simpa only [number, numT] using lt
  have lx := direct_held_length x.dispatch
  have ly := direct_held_length y.dispatch
  rw [numS] at lx
  rw [numT] at ly
  have remain : (freshEnd s).reg 18#5 = (freshEnd t).reg 18#5 :=
    lx.trans (lenS.trans (pub.length.trans (lenT.symm.trans ly.symm)))
  have residual : freshResidual s = freshResidual t := congrArg (fun z : Addr => z.toNat % 128) pub.length
  have tailT : TailSite base t (freshEnd t) n (freshBytes t) (freshResidual s) := residual.symm ▸ y.tail
  obtain ⟨es, one, two, tailCost⟩ := tail_site_matched left right pub x.tail tailT (ps.append xPath) (pt.append yPath)
    (pub.payload left right (congrArg (fun z : Addr => 128 * z.toNat) count)) remain
  rw [numS] at coreCost
  change events.length ≤ 16400 * (freshCount s).toNat + 71 at coreCost
  simp only [List.length_append] at tailCost
  exact ⟨es, one, residual ▸ two, by omega⟩

end Crypto.SHA512Update.RISCV64
