import Proofs.X25519.RISCV64SwapReplay
import Proofs.X25519.RISCV64Loop

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (CodeGrants)

theorem mask_rights {s : CPU} (area : InverseArea s) (i : Fin 255)
    (index : s.reg 19 = BitVec.ofNat 64 i.val) : accessGrants swapMaskCode s := by
  have place := address_effect s i index
  have within : 8 * (i.val / 64) + 8 ≤ 32 := by have := i.isLt; omega
  have address : limbAddress s i.val = (inverseArea (s.reg 2)).base + BitVec.ofNat 64 (240 + 8 * (i.val / 64)) := by
    unfold limbAddress inverseArea
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have permitted := area.local_read (240 + 8 * (i.val / 64)) 8 (by omega)
  have aligned : (limbAddress s i.val).toNat % 8 = 0 := by
    unfold limbAddress
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h := area.aligned
    omega
  have one : Access.permitted (run selectAddress s).mem (.read ((run selectAddress s).reg 5) .double) = true := by
    rw [place.1, place.2.2.2.2.1]
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr aligned, by rw [address]; exact permitted⟩
  have rest (t : CPU) : accessGrants ([shiftLimb, selectBit] ++ chooseMask) t := by
    exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  have read (t : CPU) : (scalarLoad.accesses t).drop 1 = [Access.read (t.reg 5) .double] := by
    change [Access.read (t.reg 5 + 0#64) .double] = _
    rw [BitVec.add_zero]
  change true = true ∧ true = true ∧ true = true ∧
    ((scalarLoad.accesses (run selectAddress s)).drop 1).all
      (Access.permitted (run selectAddress s).mem) = true ∧
    accessGrants ([shiftLimb, selectBit] ++ chooseMask) (scalarLoad.step (run selectAddress s))
  exact ⟨rfl, rfl, rfl, by simp only [read, List.all_cons, List.all_nil, Bool.and_true, one], rest _⟩

theorem RoundRun.replayed {base : Addr} {s out : CPU} {key : Nat} {i : Fin 255} {previous : Bool}
    (round : RoundRun base s out key i previous) (entry : LoopHead base key i previous s)
    (even : base.toNat % 2 = 0) (images : NativeImages base s) (area : InverseArea s) :
    ∃ events, NativePath base s events out := by
  obtain ⟨swapped, worked, exchanges, operations, done⟩ := round.parts
  have headReplay := top_fragment (ops := swapMaskCode) (by decide +kernel) entry.pc (images.grants .top even)
    (mask_rights area i entry.counter)
  have word : s.mem.read64 (limbAddress s i.val) = scalarLimb key (i.val / 64) :=
    entry.scalar ⟨i.val / 64, by have := i.isLt; omega⟩
  obtain ⟨_, _, _, stack, _, pos⟩ := swap_mask_effect s i key previous entry.counter entry.prior word
  have start : (run swapMaskCode s).pc = base + BitVec.ofNat 64 (prepareOffset 0) := by
    rw [pos, entry.pc, BitVec.add_assoc]
    rfl
  obtain ⟨_, swaps⟩ := exchanges.replayed start even (headReplay.images images) (area.keep headReplay stack) rfl rfl rfl
  have afterSwaps := headReplay.append swaps
  have atRemember : swapped.pc = base + 218#64 := by
    rw [exchanges.ret, BitVec.add_assoc]
    rfl
  have rememberRun := top_fragment (ops := [remember]) (by decide +kernel) atRemember
    ((afterSwaps.images images).grants .top even) (by exact ⟨rfl, trivial⟩)
  have front := afterSwaps.append rememberRun
  have atWork : (remember.step swapped).pc = base + BitVec.ofNat 64 (workPC 0) := by
    change swapped.pc + 2#64 = _
    rw [atRemember, BitVec.add_assoc]
    rfl
  have stackEq := remember_keeps swapped 2 (by decide)
  have nextStack := stackEq.trans ((exchanges.saved 2 (by simp [holdsWorkRegister])).trans stack)
  obtain ⟨_, work⟩ := operations.replayed atWork even (front.images images) (area.keep front nextStack)
  have latch : worked.pc = base + 398#64 := operations.last_pc atWork
  have before := front.append work
  have finish := top_fragment (ops := [decrement, continueRound]) (by decide +kernel) latch
    ((before.images images).grants .top even) (by exact ⟨rfl, rfl, trivial⟩)
  rw [done]
  exact ⟨_, before.append finish⟩

theorem LoopRun.replayed {base : Addr} {s out : CPU} {key n : Nat} {previous last : Bool}
    (run : LoopRun base key n previous s last out) (fit : n < 255)
    (entry : LoopHead base key ⟨n, fit⟩ previous s) (even : base.toNat % 2 = 0)
    (images : NativeImages base s) (area : InverseArea s) :
    ∃ events, NativePath base s events out := by
  induction run with
  | last one => exact one.replayed entry even images area
  | @more n previous last s mid out fits one tail ih =>
    obtain ⟨_, head⟩ := one.replayed entry even images area
    have positive : 0 < n + 1 := by omega
    have next : LoopHead base key ⟨n, by omega⟩ (key.testBit (n + 1)) mid :=
      ⟨by simpa only [if_pos positive] using one.pc, one.counter.trans (predecessor n fits),
        one.prior, one.stack ▸ entry.reserved, fun j => (one.scalar j).trans (entry.scalar j)⟩
    obtain ⟨_, rest⟩ := ih (by omega) next (head.images images) (area.keep head one.stack)
    exact ⟨_, head.append rest⟩

end Crypto.X25519.Ladder.RISCV64
