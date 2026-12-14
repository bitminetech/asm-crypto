import Proofs.Secp256k1ModPow.X86Cycle

open Crypto.P256.ModPow (round limbAt exponent_bit referenceValue round_correct next_index)

namespace Crypto.Secp256k1.ModPow.X86_64

open X86

def runRounds : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s => runRounds n (cycle s)

structure CompleteRounds (n : Nat) (s t : Cpu) : Prop where
  pc : t.rip = if 0 < n then s.rip + 111#64 else s.rip
  live : t.ms = none
  ready : RoundReady t
  stack : t.regs.get .rsp = s.regs.get .rsp
  dest : t.regs.get .rbx = s.regs.get .rbx
  exponent : t.regs.get .rbp = s.regs.get .rbp
  table : t.regs.get .r12 = s.regs.get .r12
  value : accumulator t = referenceValue (tableModulus s) (multiplicand s) (exponentValue s)
  frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → ¬(squareSlot s).Contains p → t.mem.read p = s.mem.read p

attribute [local irreducible] cycle

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem rounds_effect {base : Val} (h : RoundCode base) (n : Nat) (s : Cpu) (fits : n ≤ 256)
    (pc : 0 < n → s.rip = base + 103#64) (live : s.ms = none) (ready : RoundReady s)
    (counter : 0 < n → s.regs.get .r13 = BitVec.ofNat 64 (n - 1))
    (seed : accumulator s = referenceValue (tableModulus s) (multiplicand s) (exponentValue s / 2 ^ n)) :
    CompleteRounds n s (runRounds n s) := by
  induction n generalizing s with
  | zero =>
    refine ⟨?_, live, ready, rfl, rfl, rfl, rfl, ?_, fun _ _ _ _ => rfl⟩
    · simp [runRounds]
    · simpa only [runRounds, pow_zero, Nat.div_one] using seed
  | succ n ih =>
    let idx : Fin 256 := ⟨n, by omega⟩
    let next := cycle s
    have executed : CompletedCycle s next idx :=
      cycle_effect h s idx (pc (Nat.succ_pos n)) live (counter (Nat.succ_pos n)) ready
    have value : accumulator next = referenceValue (tableModulus s) (multiplicand s) (exponentValue s / 2 ^ n) := by
      rw [executed.value, seed]
      exact round_correct _ _ _ _ ready.modulus.positive ready.modulus.coprime_radix ready.baseReduced
    have invariant : accumulator next = referenceValue (tableModulus next) (multiplicand next) (exponentValue next / 2 ^ n) := by
      rw [executed.modulus, executed.base, executed.bits]
      exact value
    have nextPC (more : 0 < n) : next.rip = base + 103#64 := by
      rw [executed.pc, if_pos more]
      exact pc (Nat.succ_pos _)
    have nextIndex (more : 0 < n) : next.regs.get .r13 = BitVec.ofNat 64 (n - 1) :=
      executed.index.trans (next_index n more)
    have rest := ih next (by omega) nextPC executed.live executed.ready nextIndex invariant
    change CompleteRounds (n + 1) s (runRounds n next)
    refine ⟨?_, rest.live, rest.ready, rest.stack.trans executed.stack, rest.dest.trans executed.output,
      rest.exponent.trans executed.exponent, rest.table.trans executed.table, ?_, ?_⟩
    · rw [rest.pc, executed.pc, if_pos (Nat.succ_pos n)]
      by_cases more : 0 < n <;> simp only [idx, more, if_true, if_false]
    · rw [rest.value, executed.modulus, executed.base, executed.bits]
    · intro p stack output tmp
      have first : nestedStack next = nestedStack s := by
        simp only [nestedStack, workArea, executed.stack]
      have second : resultSlot next = resultSlot s := by
        simp only [resultSlot, workArea, executed.stack]
      exact (rest.frame p (by rwa [first]) (by rwa [second]) (by simpa only [squareSlot, workArea, executed.stack] using tmp)).trans (executed.frame p stack output tmp)

end Crypto.Secp256k1.ModPow.X86_64
