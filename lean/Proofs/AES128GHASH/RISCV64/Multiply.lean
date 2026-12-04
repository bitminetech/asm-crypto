import Proofs.AES128GHASH.RISCV64.Loop

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU)

def runMultiply (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => cycle (runMultiply s n)

def mulSteps (s : LimbsState) : Nat → LimbsState
  | 0 => s
  | n + 1 => step (mulSteps s n)

theorem mulSteps_start (x h : Limbs) (n : Nat) :
    mulSteps ⟨x, ⟨0, 0⟩, h⟩ n = run x h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mulSteps, run, ih]

private theorem ofNat_sub_one (n : Nat) (positive : 0 < n) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  simp only [BitVec.ofNat_add, BitVec.add_sub_cancel]

attribute [local irreducible] cycle

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem multiply_effect (s : CPU) (constant : hasReduction s) (k n : Nat)
    (kFit : k ≤ 128) (bound : n ≤ k) (initial : rounds s = BitVec.ofNat 64 k) :
    let out := runMultiply s n
    rounds out = BitVec.ofNat 64 (k - n) ∧ limbsState out = mulSteps (limbsState s) n ∧
    out.mem = s.mem ∧ hasReduction out ∧
    out.pc = (if 0 < n ∧ n = k then s.pc + 68#64 else s.pc) := by
  induction n with
  | zero => simp [runMultiply, mulSteps, initial, constant]
  | succ n ih =>
    let before := runMultiply s n
    obtain ⟨bc, bs, bm, bk, bp⟩ := ih (by omega)
    obtain ⟨cc, cs, cm, ck, cp⟩ := cycle_effect before bk
    have count : rounds before = BitVec.ofNat 64 (k - n) := bc
    have reduced : rounds before - 1#64 = BitVec.ofNat 64 (k - (n + 1)) := by
      rw [count, ofNat_sub_one _ (by omega)]
      congr 1
    refine ⟨cc.trans reduced, cs.trans (congrArg step bs), cm.trans bm, ck, ?_⟩
    have beforePC : before.pc = s.pc := by
      simpa [show ¬ (0 < n ∧ n = k) by omega] using bp
    have last : rounds before = 1#64 ↔ n + 1 = k := by
      rw [count]
      constructor
      · intro eq
        have h := congrArg BitVec.toNat eq
        simp [Nat.mod_eq_of_lt (show k - n < 2 ^ 64 by omega)] at h
        omega
      · intro eq
        rw [show k - n = 1 by omega]
    change (cycle before).pc = _
    rw [cp, beforePC, if_congr last rfl rfl]
    simp

theorem multiply_product (s : CPU) (constant : hasReduction s)
    (count : rounds s = 128#64) (sumZero : (limbsState s).sum = ⟨0, 0⟩) :
    (limbsState (runMultiply s 128)).sum.pack =
      mul (limbsState s).input.pack (limbsState s).factor.pack := by
  have progress := (multiply_effect s constant 128 128 (by decide) (by decide) count).2.1
  rw [progress, show limbsState s = ⟨(limbsState s).input, ⟨0, 0⟩, (limbsState s).factor⟩ by
    rw [← sumZero]]
  rw [mulSteps_start]
  exact full_product _ _

#print axioms multiply_product
end AES128GHASH.RV64
