import Proofs.Secp256k1ModPow.ARMProgress

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.P256.ModMul (radix)
open Crypto.P256.ModPow (referenceValue round_correct)

def runRounds : Nat → Arm64.State → Arm64.State
  | 0, s => s
  | n + 1, s => runRounds n (cycle s)

structure RoundsResult (s out : Arm64.State) : Prop where
  ready : Ready out
  stack : out.sp = s.sp
  status : out.status = s.status
  result : out.readReg64 .x19 = s.readReg64 .x19
  exponent : out.readReg64 .x20 = s.readReg64 .x20
  table : out.readReg64 .x21 = s.readReg64 .x21
  stable : Updated s out
  pc : out.pc = s.pc + 88#64
  value : accValue out = referenceValue (tableValue s) (baseValue s) (exponentValue s)

theorem successor_index (i : Nat) (positive : 0 < i) :
    BitVec.ofNat 64 i - 1#64 = BitVec.ofNat 64 (i - 1) := by
  have two : i = (i - 1) + 1 := by omega
  conv_lhs => rw [two, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rounds_effect (n : Nat) (s : Arm64.State) (positive : 0 < n) (fits : n ≤ 256)
    (initial : Ready s) (coprime : Nat.Coprime radix (tableValue s))
    (index : s.readReg64 .x22 = BitVec.ofNat 64 (n - 1))
    (value : accValue s = referenceValue (tableValue s) (baseValue s) (exponentValue s / 2 ^ n)) :
    RoundsResult s (runRounds n s) := by
  induction n generalizing s with
  | zero => omega
  | succ n recur =>
    let b : Fin 256 := ⟨n, by omega⟩
    let next := cycle s
    have one : CycleResult s next b := cycle_effect s b initial index
    have numeric : accValue next = referenceValue (tableValue s) (baseValue s) (exponentValue s / 2 ^ n) := by
      rw [one.value, value]
      exact round_correct _ _ _ _ initial.modulo.positive coprime initial.baseBound
    have pc := one.pc
    change next.pc = (if n = 0 then s.pc + 88#64 else s.pc) at pc
    change RoundsResult s (runRounds n next)
    by_cases last : n = 0
    · subst n
      refine ⟨one.ready, one.stack, one.status, one.result, one.exponent, one.table, one.stable, ?_, ?_⟩
      · simpa using pc
      · simpa using numeric
    · have indexNext : next.readReg64 .x22 = BitVec.ofNat 64 (n - 1) := one.index.trans (successor_index n (by omega))
      have nextValue : accValue next = referenceValue (tableValue next) (baseValue next) (exponentValue next / 2 ^ n) := by
        rw [one.stable.table, one.stable.base, one.stable.exponent]
        exact numeric
      have nextCoprime : Nat.Coprime radix (tableValue next) := by rwa [one.stable.table]
      have rest := recur next (by omega) (by omega) one.ready nextCoprime indexNext nextValue
      refine ⟨rest.ready, rest.stack.trans one.stack, rest.status.trans one.status, rest.result.trans one.result,
        rest.exponent.trans one.exponent, rest.table.trans one.table, one.stable.chain one.stack rest.stable, ?_, ?_⟩
      · rw [rest.pc, pc, if_neg last]
      · rw [rest.value, one.stable.table, one.stable.base, one.stable.exponent]

end Crypto.Secp256k1.ModPow.ARM64
