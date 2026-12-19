import Proofs.BlsMillerLoop.Callee

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

/-- The machine reaches the latch after each row, including the last one.
    Between two iterations the cursor is advanced by exactly one record. -/
theorem sweep_induction {α : Type} (R : α → α → Prop)
    (join : ∀ {a b c}, R a b → R b c → R a c)
    (enter : List Row → Row → List Row → α → Prop)
    (leave : List Row → α → Prop)
    (body : ∀ {left r right a}, enter left r right a → ∃ b, R a b ∧
      match right with
      | [] => leave (left ++ [r]) b
      | y :: ys => enter (left ++ [r]) y ys b)
    {left r right a} (start : enter left r right a) :
    ∃ b, R a b ∧ leave (left ++ r :: right) b := by
  induction right generalizing left r a with
  | nil => exact body start
  | cons y ys ih =>
    obtain ⟨b,h,k⟩ := body start
    obtain ⟨c,j,last⟩ := ih (left := left ++ [r]) (r := y) (a := b) k
    exact ⟨c,join h j,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using last⟩

/-- At the first bit the accumulator is still one. Later rounds square
    the previous accumulator, then perform the two sweeps selected by the bit. -/
def round (i : Nat) (s : State) : State := process i (if i = 62 then s else square s)

theorem round_low {i : Nat} (h : i < 62) (s : State) :
    round i s = process i (square s) := by rw [round, if_neg (Nat.ne_of_lt h)]

theorem round_high (s : State) : round 62 s = process 62 s := by rw [round,if_pos rfl]

def finishRounds (i : Nat) (s : State) := run i (round i s)

theorem finish_step {i : Nat} (h : i+1 ≤ 62) (s : State) :
    finishRounds (i+1) s = finishRounds i (round (i+1) s) := by
  rw [finishRounds,run_step,finishRounds,round_low (by omega : i < 62)]

theorem finish_zero_round (s : State) : finishRounds 0 s = round 0 s := run_zero _

theorem finish_start (xs : List Pair) : finishRounds 62 (start xs) = evaluate xs := by
  rw [finishRounds,round_high];rfl

theorem round_induction {α : Type} (R : α → α → Prop)
    (join : ∀ {a b c}, R a b → R b c → R a c)
    (enter : Nat → State → α → Prop) (leave : State → α → Prop)
    (body : ∀ {i s a}, i ≤ 62 → enter i s a → ∃ b, R a b ∧
      match i with
      | 0 => leave (round i s) b
      | j+1 => enter j (round i s) b)
    {i s a} (hi : i ≤ 62) (h : enter i s a) :
    ∃ b, R a b ∧ leave (finishRounds i s) b := by
  induction i generalizing s a with
  | zero => rw [finish_zero_round];exact body hi h
  | succ i ih =>
    obtain ⟨b,k,q⟩ := body hi h
    obtain ⟨c,l,t⟩ := ih (a := b) (s := round (i+1) s) (by omega) q
    exact ⟨c,join k l,by rw [finish_step hi];exact t⟩

theorem all_rounds {α : Type} (R : α → α → Prop)
    (join : ∀ {a b c}, R a b → R b c → R a c)
    (enter : Nat → State → α → Prop) (leave : State → α → Prop)
    (body : ∀ {i s a}, i ≤ 62 → enter i s a → ∃ b, R a b ∧
      match i with
      | 0 => leave (round i s) b
      | j+1 => enter j (round i s) b)
    {xs : List Pair} {a} (h : enter 62 (start xs) a) :
    ∃ b, R a b ∧ leave (evaluate xs) b := by
  rw [← finish_start]
  exact round_induction R join enter leave body (Nat.le_refl 62) h

#print axioms sweep_induction
#print axioms round_low
#print axioms round_high
#print axioms finish_step
#print axioms finish_zero_round
#print axioms finish_start
#print axioms round_induction
#print axioms all_rounds

end Crypto.BlsMillerLoop
