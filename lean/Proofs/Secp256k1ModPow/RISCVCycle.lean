import Proofs.Secp256k1ModPow.RISCVIteration

open Crypto.P256.ModPow (round limbAt exponent_bit referenceValue round_correct next_index)

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

structure CompletedCycle (s t : CPU) (i : Fin 256) : Prop where
  pc : t.pc = if 0 < i.val then s.pc else s.pc + 70#64
  pointers : Pointers s t
  index : t.reg 20 = BitVec.ofNat 64 i.val - 1#64
  ready : RoundReady t
  base : multiplicand t = multiplicand s
  table : modulus t = modulus s
  bits : exponentValue t = exponentValue s
  value : accumulator t = round (modulus s) (multiplicand s) (exponentValue s) i.val (accumulator s)
  frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → ¬(squareSlot s).Contains p → t.mem.cells p = s.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3800000 in
theorem cycle_effect {base : Addr} (aligned : base.toNat % 2 = 0) (s : CPU) (i : Fin 256)
    (pc : s.pc = base + 86#64) (counter : s.reg 20 = BitVec.ofNat 64 i.val)
    (ready : RoundReady s) : CompletedCycle s (cycle s) i := by
  let finished := products s
  let next := cycle s
  obtain ⟨did, value⟩ := products_effect aligned s i pc counter ready
  obtain ⟨branch, index, memory, regs⟩ := latch_effect finished i (did.counter.trans counter)
  have keep : Pointers finished next := ⟨regs _ (by decide), regs _ (by decide), regs _ (by decide), regs _ (by decide)⟩
  have saved := keep.unchanged memory
  have origin : finished.pc - 64#64 = s.pc := by
    rw [show finished.pc = s.pc + 64#64 from did.pc, BitVec.add_sub_cancel]
  have acc : accumulator next = accumulator finished := by
    simp only [accumulator, show next.mem = _ from memory, keep.result_slot]
  refine ⟨?_, did.pointers.trans keep, index.trans (congrArg (fun n => n - 1#64) (did.counter.trans counter)),
    keep.ready memory did.ready, saved.base.trans did.base, saved.modulus.trans did.table,
    saved.exponent.trans did.exponent, acc.trans value, ?_⟩
  · change next.pc = _
    rw [show next.pc = _ from branch, origin, did.pc, BitVec.add_assoc]
    rfl
  · intro p stack target tmp
    rw [show next.mem = _ from memory]
    exact did.frame p stack target tmp

def runRounds : Nat → CPU → CPU
  | 0, s => s
  | n + 1, s => runRounds n (cycle s)

structure CompleteRounds (n : Nat) (s t : CPU) : Prop where
  pc : t.pc = if 0 < n then s.pc + 70#64 else s.pc
  ready : RoundReady t
  pointers : Pointers s t
  value : accumulator t = referenceValue (modulus s) (multiplicand s) (exponentValue s)
  frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → ¬(squareSlot s).Contains p → t.mem.cells p = s.mem.cells p

attribute [local irreducible] cycle

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem rounds_effect {base : Addr} (aligned : base.toNat % 2 = 0) (n : Nat) (s : CPU) (fits : n ≤ 256)
    (pc : 0 < n → s.pc = base + 86#64) (ready : RoundReady s)
    (counter : 0 < n → s.reg 20 = BitVec.ofNat 64 (n - 1))
    (seed : accumulator s = referenceValue (modulus s) (multiplicand s) (exponentValue s / 2 ^ n)) :
    CompleteRounds n s (runRounds n s) := by
  induction n generalizing s with
  | zero =>
    exact ⟨by simp [runRounds], ready, ⟨rfl, rfl, rfl, rfl⟩,
      by simpa only [runRounds, pow_zero, Nat.div_one] using seed, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let idx : Fin 256 := ⟨n, by omega⟩
    let next := cycle s
    have one : CompletedCycle s next idx := cycle_effect aligned s idx (pc (Nat.succ_pos n)) (counter (Nat.succ_pos n)) ready
    have value : accumulator next = referenceValue (modulus s) (multiplicand s) (exponentValue s / 2 ^ n) := by
      rw [one.value, seed]
      exact round_correct _ _ _ _ ready.modulo.positive ready.modulo.coprime_radix ready.baseReduced
    have nextSeed : accumulator next = referenceValue (modulus next) (multiplicand next) (exponentValue next / 2 ^ n) := by
      rw [one.table, one.base, one.bits]
      exact value
    have atRound (more : 0 < n) : next.pc = base + 86#64 := by
      rw [one.pc, if_pos more]
      exact pc (Nat.succ_pos _)
    have count (more : 0 < n) : next.reg 20 = BitVec.ofNat 64 (n - 1) := one.index.trans (next_index n more)
    have rest := ih next (by omega) atRound one.ready count nextSeed
    change CompleteRounds (n + 1) s (runRounds n next)
    refine ⟨?_, rest.ready, one.pointers.trans rest.pointers, ?_, ?_⟩
    · rw [rest.pc, one.pc, if_pos (Nat.succ_pos n)]
      by_cases more : 0 < n <;> simp only [idx, more, if_true, if_false]
    · rw [rest.value, one.table, one.base, one.bits]
    · intro p stack result tmp
      have same : nestedStack next = nestedStack s := by rw [nestedStack, nestedStack, one.pointers.work_area]
      exact (rest.frame p (by rwa [same]) (by rwa [one.pointers.result_slot]) (by rwa [one.pointers.square_slot])).trans (one.frame p stack result tmp)

end Crypto.Secp256k1.ModPow.RISCV64
