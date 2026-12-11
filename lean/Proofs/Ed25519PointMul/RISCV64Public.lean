import Proofs.Ed25519PointMul.RISCV64Ambient

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePoly_eq scalarReturn_observedPublic NativeOp)
open Crypto.SHA512Block.RISCV64 (run_linear_pc)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure SamePublic {base : Addr} (c d : Call base) : Prop where
  stack : c.cpu.reg 2#5 = d.cpu.reg 2#5
  scalar : c.cpu.reg 10#5 = d.cpu.reg 10#5
  point : c.cpu.reg 11#5 = d.cpu.reg 11#5
  result : c.cpu.reg 12#5 = d.cpu.reg 12#5
  link : c.cpu.reg 1#5 = d.cpu.reg 1#5

theorem SamePublic.workspace {base : Addr} {c d : Call base} (same : SamePublic c d) :
    stackRegion c.cpu = stackRegion d.cpu := by unfold stackRegion; rw [same.stack]

theorem observed {code : List Op} {regs : List Reg} {s t : CPU}
    (ready : PublicFlow regs s t) (someFlow : (publicPath code regs).isSome = true) :
    observePolyCode code s = observePolyCode code t := by
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp someFlow
  rw [observePoly_eq, observePoly_eq]
  exact (public_path flow ready).1

theorem zeroReg (s t : CPU) : s.reg 0#5 = t.reg 0#5 :=
  (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm

theorem entryPublic {base : Addr} {c d : Call base} (same : SamePublic c d) :
    observePolyCode entryCode c.start = observePolyCode entryCode d.start := by
  have ready : PublicFlow [0,2,10,11,12,1] c.start d.start := by
    refine ⟨c.entry.trans d.entry.symm, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zeroReg _ _
    · exact same.stack
    · exact same.scalar
    · exact same.point
    · exact same.result
    · exact same.link
  exact observed ready (by decide +kernel)

theorem dispatchPublic (ch : Child) {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observePolyCode ch.code s = observePolyCode ch.code t := by
  have ready : PublicFlow [0,2] s t := by
    refine ⟨pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact zeroReg _ _
    · exact sp
  exact observed ready (by cases ch <;> decide +kernel)

private theorem selectPublic {s t : CPU} (equalPC : s.pc = t.pc)
    (cursor : s.reg 7#5 = t.reg 7#5) (limit : s.reg 13#5 = t.reg 13#5)
    {a b : Bool} (am : s.reg 5#5 = if a then -1#64 else 0#64) (bm : t.reg 5#5 = if b then -1#64 else 0#64)
    (sl : s.reg 13#5 = s.reg 7#5 + 128#64) (tl : t.reg 13#5 = t.reg 7#5 + 128#64)
    (safeS : (s.reg 7#5).toNat + 128 < 2^64) (safeT : (t.reg 7#5).toNat + 128 < 2^64)
    (n : Nat) (hn : n ≤ 16) : selectEvents s n = selectEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have before := ih (by omega)
    have x := selectLoop_effect s a am sl safeS n (by omega)
    have y := selectLoop_effect t b bm tl safeT n (by omega)
    have flow : PublicFlow [0,7,13] (selectLoop s n) (selectLoop t n) := by
      refine ⟨x.pc.trans ((congrArg (· + _) equalPC).trans y.pc.symm), ?_⟩
      intro r h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact zeroReg _ _
      · exact x.cursor.trans ((congrArg (· + _) cursor).trans y.cursor.symm)
      · exact x.limit.trans (limit.trans y.limit.symm)
    rw [selectEvents, selectEvents, before, observed flow (by decide +kernel)]

theorem suffixPublic {base : Addr} {c d : Call base} (same : SamePublic c d) {s t : CPU}
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = (frameRegion c.cpu).base)
    (tp : t.reg 2#5 = (frameRegion d.cpu).base) (index : s.reg 18#5 = t.reg 18#5)
    (pointer : s.reg 9#5 = t.reg 9#5) : suffixEvents s = suffixEvents t := by
  have stack : s.reg 2#5 = t.reg 2#5 := by
    rw [sp, tp]
    unfold frameRegion
    rw [same.workspace]
  let head := scalar (.srli 5 18 3#6) 4
  let rest := maskPrefix.drop 1
  have splitCode : maskPrefix = head :: rest := rfl
  have firstEvents : head.accesses s = head.accesses t := by
    change [Access.fetch s.pc 4] = [Access.fetch t.pc 4]
    rw [pc]
  have mid : PublicFlow [0,5,18,9] (head.step s) (head.step t) := by
    refine ⟨congrArg (· + 4#64) pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact zeroReg _ _
    · change ((s.advance 4).put 5#5 (s.reg 18#5 >>> 3)).reg 5#5 =
        ((t.advance 4).put 5#5 (t.reg 18#5 >>> 3)).reg 5#5
      rw [index]
      simp
    · rw [head.keeps_register _ _ (by decide), head.keeps_register _ _ (by decide)]
      exact index
    · rw [head.keeps_register _ _ (by decide), head.keeps_register _ _ (by decide)]
      exact pointer
  have front : observePolyCode maskPrefix s = observePolyCode maskPrefix t := by
    rw [splitCode, observePoly_eq, observePoly_eq]
    have flow := observed (code := rest) mid (by decide +kernel)
    rw [observePoly_eq, observePoly_eq] at flow
    change head.accesses s :: observations rest (head.step s) =
      head.accesses t :: observations rest (head.step t)
    rw [firstEvents, flow]
  have pcMid (u : CPU) : (maskedMid u).pc = u.pc + 18#64 := by
    have advance := run_linear_pc maskPrefix u (by decide +kernel)
    change (execute maskPrefix u).pc + 4#64 = _
    rw [advance, BitVec.add_assoc]
    rfl
  have tail : PublicFlow [0,2] (maskedMid s) (maskedMid t) := by
    refine ⟨(pcMid s).trans ((congrArg (· + 18#64) pc).trans (pcMid t).symm), ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact zeroReg _ _
    · have kept (u : CPU) : (maskedMid u).reg 2#5 = u.reg 2#5 := by
        change ((execute maskPrefix u).advance 4 |>.put 5#5 _).reg 2#5 = _
        simpa only [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 5#5),
          if_neg (by decide : (2#5 : Reg) ≠ 0#5), Crypto.RISCV64.reg_advance] using
          execute_keeps_register maskPrefix u 2#5 (by decide +kernel)
      exact (kept _).trans (stack.trans (kept _).symm)
  have m : maskEvents s = maskEvents t := by
    rw [maskEvents, maskEvents, front, observed tail (by decide +kernel), pc]
  have a := pointMask_effect s
  have b := pointMask_effect t
  have maskedPC : (masked s).pc = (masked t).pc := a.pc.trans ((congrArg (· + _) pc).trans b.pc.symm)
  have cursors : (masked s).reg 7#5 = (masked t).reg 7#5 := a.start.trans (stack.trans b.start.symm)
  have limits : (masked s).reg 13#5 = (masked t).reg 13#5 :=
    a.limit.trans ((congrArg (· + _) stack).trans b.limit.symm)
  have limitS : (masked s).reg 13#5 = (masked s).reg 7#5 + 128#64 :=
    a.limit.trans (congrArg (· + _) a.start.symm)
  have limitT : (masked t).reg 13#5 = (masked t).reg 7#5 + 128#64 :=
    b.limit.trans (congrArg (· + _) b.start.symm)
  have maskS : (masked s).reg 5#5 = if !scalarBit s then -1#64 else 0#64 := by
    unfold masked
    rw [a.mask]
    cases scalarBit s <;> rfl
  have maskT : (masked t).reg 5#5 = if !scalarBit t then -1#64 else 0#64 := by
    unfold masked
    rw [b.mask]
    cases scalarBit t <;> rfl
  have safeS : ((masked s).reg 7#5).toNat + 128 < 2^64 := (a.start.trans sp).symm ▸ c.slotNoWrap
  have safeT : ((masked t).reg 7#5).toNat + 128 < 2^64 := (b.start.trans tp).symm ▸ d.slotNoWrap
  have xy := selectPublic maskedPC cursors limits maskS maskT limitS limitT safeS safeT 16 (by decide)
  have x := selectLoop_effect (masked s) _ maskS limitS safeS 16 (by decide)
  have y := selectLoop_effect (masked t) _ maskT limitT safeT 16 (by decide)
  have finalPC : (selected s).pc = (selected t).pc := x.pc.trans ((congrArg (· + _) maskedPC).trans y.pc.symm)
  simp only [suffixEvents, m, xy, latchEvents, finalPC]

theorem exitPublic {base : Addr} {c d : Call base} (same : SamePublic c d)
    {s t : CPU} (left : LoopBoundary c s 0) (right : LoopBoundary d t 0) :
    observePolyCode outputCode s = observePolyCode outputCode t ∧
    observePolyCode returnCode (copied s) = observePolyCode returnCode (copied t) := by
  have pc : s.pc = t.pc := left.pc.trans right.pc.symm
  have sp : s.reg 2#5 = t.reg 2#5 := by
    rw [left.stack, right.stack]
    unfold frameRegion
    rw [same.workspace]
  have dest : s.reg 8#5 = t.reg 8#5 := by
    rw [left.dest, right.dest]
    unfold outputRegion
    rw [same.result]
  have flow : PublicFlow [0,2,8] s t := by
    refine ⟨pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact zeroReg _ _
    · exact sp
    · exact dest
  have returnFlow : PublicFlow [0,2] (copied s) (copied t) := by
    have x := run_linear_pc outputCode s (by decide +kernel)
    have y := run_linear_pc outputCode t (by decide +kernel)
    refine ⟨x.trans ((congrArg (· + _) pc).trans y.symm), ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact zeroReg _ _
    · exact (execute_keeps_register outputCode s 2#5 (by decide +kernel)).trans
        (sp.trans (execute_keeps_register outputCode t 2#5 (by decide +kernel)).symm)
  refine ⟨observed flow (by decide +kernel), ?_⟩
  rw [show returnCode = returnCode.dropLast ++ [scalar .ret 2] by decide +kernel]
  exact scalarReturn_observedPublic returnFlow (by decide +kernel)

end Crypto.Ed25519.PointMul.RISCV64

