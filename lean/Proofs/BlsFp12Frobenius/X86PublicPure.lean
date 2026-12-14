import Proofs.BlsFp12Frobenius.X86StageBase

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before)

def pureEvents : List Instr → Val → List Event
  | [], _ => []
  | i :: tail, initial => (initial, i, []) :: pureEvents tail (initial + BitVec.ofNat 64 i.len)

def prefixLinear : List Instr → Bool
  | [] => true
  | i :: tail => (tail.isEmpty || Crypto.X86_64.linear i) && prefixLinear tail

theorem observe_pure (ops : List Instr) (s : Cpu) (live : (execute ops s).ms = none)
    (supported : ops.all wrapperChecked = true) (linear : prefixLinear ops = true)
    (noData : ∀ i ∈ ops, ∀ s, wrapperAccesses s i = some []) :
    observeOps ops s = pureEvents ops s.rip := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at supported
    simp only [prefixLinear, Bool.and_eq_true] at linear
    change (s.rip, i, (wrapperAccesses s i).getD []) :: observeOps tail (step i s) = _
    rw [noData i (by simp)]
    cases tail with
    | nil => rfl
    | cons next tail =>
      have later : (execute (next :: tail) (step i s)).ms = none := live
      have stepLive := execute_live_before (next :: tail) (step i s) later
      have nextPc := (wrapper_checked supported.1).next_pc (execute_live_before _ _ live) stepLive (by simpa using linear.1)
      rw [ih _ later supported.2 linear.2 (fun j h => noData j (List.mem_cons_of_mem _ h)), nextPc]
      rfl

theorem negate_pure (s : Cpu) (live : (execute readyNegate s).ms = none) :
    observeOps readyNegate s = pureEvents readyNegate s.rip := by
  apply observe_pure _ _ live (by decide +kernel) (by decide +kernel)
  intro i h t
  simp only [readyNegate, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rfl

theorem multiply_pure (s : Cpu) (live : (execute readyMultiply s).ms = none) :
    observeOps readyMultiply s = pureEvents readyMultiply s.rip := by
  apply observe_pure _ _ live (by decide +kernel) (by decide +kernel)
  intro i h t
  simp only [readyMultiply, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem count_pure (s : Cpu) (live : (execute count s).ms = none) :
    observeOps count s = pureEvents count s.rip := by
  apply observe_pure _ _ live (by decide +kernel) (by decide +kernel)
  intro i h t
  simp only [count, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

end Crypto.BlsFp12Frobenius.X86_64
