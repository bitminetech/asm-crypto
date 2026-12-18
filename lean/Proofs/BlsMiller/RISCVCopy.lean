import Proofs.BlsG2Add.RISCVFill
import Proofs.BlsFp12Conjugate.CopyMemory

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

namespace Crypto.BlsMiller.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsG2Double.RISCV64 (loop)
open Crypto.BlsG2Add.RISCV64 (count_last)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)

structure Cycle where
  ops : List Op
  src : Reg
  dst : Reg
  count : Reg
  width : Addr

def Cycle.correct (c : Cycle) : Prop :=
  ∀ s : CPU, let t := execute c.ops s
    t.mem = s.mem.write64 (s.reg c.dst) (s.mem.read64 (s.reg c.src)) ∧
    t.reg c.src = s.reg c.src + 8#64 ∧ t.reg c.dst = s.reg c.dst + 8#64 ∧
    t.reg c.count = s.reg c.count - 1#64 ∧
    t.pc = if s.reg c.count = 1#64 then s.pc + c.width else s.pc

structure Progress (c : Cycle) (s t : CPU) (total n : Nat) : Prop where
  memory : t.mem = copyWords s.mem (s.reg c.dst) (s.reg c.src) n
  source : t.reg c.src = s.reg c.src + BitVec.ofNat 64 (8*n)
  target : t.reg c.dst = s.reg c.dst + BitVec.ofNat 64 (8*n)
  count : t.reg c.count = s.reg c.count - BitVec.ofNat 64 n
  pc : t.pc = if n = total then s.pc + c.width else s.pc

theorem Cycle.progress {c : Cycle} (step : c.correct) (s : CPU) (total : Nat)
    (pos : 0 < total) (small : total < 2^64) (count : s.reg c.count = BitVec.ofNat 64 total)
    (src : (copiedRegion (s.reg c.src) total).Valid)
    (dst : (copiedRegion (s.reg c.dst) total).Valid)
    (sep : (copiedRegion (s.reg c.dst) total).Disjoint (copiedRegion (s.reg c.src) total))
    (n : Nat) (fits : n ≤ total) : Progress c s (loop c.ops n s) total n := by
  induction n with
  | zero => exact ⟨rfl, by simp [loop], by simp [loop], by simp [loop], by rw [if_neg (by omega)]; rfl⟩
  | succ n ih =>
    let prior := loop c.ops n s
    have old := ih (by omega)
    obtain ⟨mem,read,write,remaining,loc⟩ := step prior
    have here : prior.pc = s.pc := by simpa only [if_neg (by omega : n ≠ total)] using old.pc
    have last : prior.reg c.count = 1#64 ↔ n+1 = total := by
      rw [old.count,count]
      exact count_last small (by omega)
    change Progress c s (execute c.ops prior) total (n+1)
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [mem,old.memory,old.source,old.target,
        source_word _ _ _ n n total dst src (.inr sep) (Nat.le_refl _) (by omega)]
      rfl
    · rw [read,old.source,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [write,old.target,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [remaining,old.count,BitVec.sub_sub,BitVec.ofNat_add]
    · rw [loc,here]
      by_cases final : n+1 = total
      · rw [if_pos (last.mpr final),if_pos final]
      · rw [if_neg (fun h => final (last.mp h)),if_neg final]

#print axioms Cycle.progress

end Crypto.BlsMiller.RISCV64
