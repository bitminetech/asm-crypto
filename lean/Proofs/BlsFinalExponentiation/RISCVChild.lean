import Proofs.BlsFinalExponentiation.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256 (stackRegion regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents)

def childBudget : Op → Nat
  | .inverse => BlsFp12Inverse.RISCV64.instructionBound
  | .conjugate => 818
  | .multiply _ => BlsFp12MulStandard.RISCV64.instructionBound
  | .frobenius => BlsFp12Frobenius.RISCV64.traceCount
  | .power _ => BlsFp12CyclotomicPow.RISCV64.traceBound

def machine (start : CPU) (sc : BorrowScope) : Machine CPU (List Observation) where
  memory := CPU.mem
  run := Path start sc
  append := fun first last => first.append last
  cost st := (segment st).length + childBudget st.site.op

def Platform (s t : CPU) := ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r

structure Returned (l : Layout) (site : Site) (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  status : t.reg 10#5 = 0#64
  pointers : Pointers l t
  platform : Platform s t
  effect : Effect l site s.mem t.mem

def Paired (x y : CPU) (a b : BorrowScope) (l : Layout) (site : Site) (s t : CPU) : Prop :=
  ∃ u v events, events.length ≤ childBudget site.op ∧
    Path x a s events u ∧ Path y b t events v ∧
    Returned l site s u ∧ Returned l site t v

structure AtCall (start : CPU) (l : Layout) (st : Stage) (s : CPU) : Prop extends Located start.pc l st s where
  depth : l.child = stackRegion (s.reg 2#5) 3728
  valid : l.child.Valid

theorem AtCall.inside {start : CPU} {l : Layout} {st : Stage} {s : CPU}
    (h : AtCall start l st s) (n : Nat) (bound : n ≤ 3728) (p : Addr)
    (hit : (stackRegion (s.reg 2#5) n).Contains p) : l.child.Contains p := by
  apply regionSlice_inside _ (3728 - n) n h.valid
  · rw [h.depth]
    change 3728 - n + n ≤ 3728
    omega
  · rw [h.depth, stackRegion_slice _ _ _ _ (by omega), Nat.sub_sub_self bound]
    exact hit

theorem Pointers.kept {l : Layout} {s t : CPU} (h : Pointers l s)
    (keep : BlsFp6Inverse.RISCV64.Kept s t) : Pointers l t :=
  ⟨(keep 9 (by decide)).trans h.dst,(keep 18 (by decide)).trans h.src,
    (keep 19 (by decide)).trans h.work,(keep 20 (by decide)).trans h.table⟩

theorem Pointers.saved {l : Layout} {s t : CPU} (h : Pointers l s)
    (keep : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) : Pointers l t :=
  ⟨(keep 2).trans h.dst,(keep 3).trans h.src,(keep 4).trans h.work,(keep 5).trans h.table⟩

theorem platform_kept {s t : CPU} (h : BlsFp6Inverse.RISCV64.Kept s t) : Platform s t := by
  rintro r (rfl | rfl) <;> exact h _ (by decide)

end Crypto.BlsFinalExponentiation.RISCV64
