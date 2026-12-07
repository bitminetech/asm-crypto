import Proofs.BlsFp2Sqrt.RISCVComparePath

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

def compareTrace (pc left right : Addr) : Nat → List (List Access)
  | 0 => []
  | n+1 => compareEvents pc left right ++ compareTrace pc (left+8#64) (right+8#64) n

structure CompareReads (s : CPU) (n : Nat) : Prop where
  left : ∀ i < n, (Access.read (s.reg 11#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true
  right : ∀ i < n, (Access.read (s.reg 12#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

theorem append_replays {bytes : List (Array UInt8)} {base : Addr} {s m t : CPU}
    {before after : List (List Access)} (left : Replay bytes base s before m)
    (right : Replay bytes base m after t) : Replay bytes base s (before ++ after) t := by
  induction left with
  | nil => exact right
  | step fetched granted _ ih => exact .step fetched granted (ih right)

theorem compare_many_linked {base : Addr} (c : Invocation base) {s : CPU}
    (mapped : Mapped base s) (n : Nat) (count : s.reg 13#5 = BitVec.ofNat 64 n)
    (small : n ≤ 6) (allowed : CompareReads s n) (offset : Nat) (site : offset = 102 ∨ offset = 234)
    (pc : s.pc = base + BitVec.ofNat 64 offset) :
    Replay riscvInstructions base s (compareTrace s.pc (s.reg 11#5) (s.reg 12#5) n) (compareMany n s) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    let next := compareIteration s
    have firstGrant : CompareGrants s :=
      ⟨by simpa only [show BitVec.ofNat 64 (8*0) = 0#64 from rfl, BitVec.add_zero] using
          allowed.left 0 (Nat.zero_lt_succ n),
        by simpa only [show BitVec.ofNat 64 (8*0) = 0#64 from rfl, BitVec.add_zero] using
          allowed.right 0 (Nat.zero_lt_succ n)⟩
    have head := comparison_step c mapped firstGrant offset site pc
    have step : CompareIteration s next n := compare_iteration n count (by omega)
    cases n with
    | zero => simpa only [compareTrace, List.append_nil, compareMany] using head
    | succ k =>
      have stay : next.pc = s.pc := step.pc.trans (if_neg (Nat.succ_ne_zero k))
      have bump (i : Nat) : 8#64 + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * (i+1)) := by
        rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_comm]
      have after : CompareReads next (k+1) := by
        constructor
        · intro i fits
          rw [step.lhs, step.memory, BitVec.add_assoc, bump]
          exact allowed.left (i+1) (by omega)
        · intro i fits
          rw [step.rhs, step.memory, BitVec.add_assoc, bump]
          exact allowed.right (i+1) (by omega)
      have rest := ih (mapped_after head mapped) step.counter (by omega) after (stay.trans pc)
      have trace : compareTrace next.pc (next.reg 11#5) (next.reg 12#5) (k+1) =
          compareTrace s.pc (s.reg 11#5+8#64) (s.reg 12#5+8#64) (k+1) := by rw [stay, step.lhs, step.rhs]
      rw [trace] at rest
      exact append_replays head rest

theorem compare_loop_positive {base : Addr} (c : Invocation base) {s : CPU}
    (mapped : Mapped base s) (permissions : UnderScope c s) (count : s.reg 13#5 = 6#64)
    (allowed : CompareReads s 6) (offset : Nat) (site : offset = 102 ∨ offset = 234)
    (pc : s.pc = base + BitVec.ofNat 64 offset) :
    Native c s (compareTrace s.pc (s.reg 11#5) (s.reg 12#5) 6) (compareMany 6 s) :=
  .segment (i := .wrapper) mapped permissions wrapper_sail
    (compare_many_linked c mapped 6 count (by decide) allowed offset site pc)

end Crypto.BlsFp2Sqrt.RISCV64
