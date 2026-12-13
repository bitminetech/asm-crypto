import Proofs.Poly1305.RISCV64BlocksPath
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access)

def blockPublic : List Reg := [0#5, 1#5, 2#5, 10#5, 11#5, 12#5]
def tailPublic : List Reg := 6#5 :: blockPublic

def flowChecked (ops : List Op) (before after : List Reg) : Bool :=
  match publicPath ops before with
  | some regs => after.all regs.contains
  | none => false

def TraceFlow (ops : List Op) (s t : CPU) (regs : List Reg) : Prop :=
  observations ops s = observations ops t ∧ PublicFlow regs (execute ops s) (execute ops t)

theorem flow_fragment {ops : List Op} {before after : List Reg} {s t : CPU}
    (checked : flowChecked ops before after = true) (same : PublicFlow before s t) :
    TraceFlow ops s t after := by
  unfold flowChecked at checked
  split at checked
  · rename_i regs exactPath
    obtain ⟨trace, values⟩ := public_path exactPath same
    exact ⟨trace, values.pc, fun r hr => values.regs r
      (List.contains_iff_mem.mp (List.all_eq_true.mp checked r hr))⟩
  · contradiction

theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

theorem TraceFlow.append {a b : List Op} {s t : CPU} {middle after : List Reg}
    (one : TraceFlow a s t middle) (other : TraceFlow b (execute a s) (execute a t) after) :
    TraceFlow (a ++ b) s t after := by
  refine ⟨?_, ?_⟩
  · rw [observations_append, observations_append, one.1, other.1]
  · simpa only [execute_append] using other.2

theorem blockPublic_entry (s t : CPU) (pc : s.pc = t.pc)
    (stack : s.reg 2#5 = t.reg 2#5) (state : s.reg 10#5 = t.reg 10#5) (source : s.reg 11#5 = t.reg 11#5)
    (count : s.reg 12#5 = t.reg 12#5) (link : s.reg 1#5 = t.reg 1#5) : PublicFlow blockPublic s t := by
  refine ⟨pc, ?_⟩
  intro r member
  simp only [blockPublic, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
  · exact link
  · exact stack
  · exact state
  · exact source
  · exact count

private theorem public_copies (n : Nat) (s t : CPU) (same : PublicFlow tailPublic s t) :
    TraceFlow (tailCopyCode n) s t tailPublic := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    have checked : flowChecked copyTailByte tailPublic tailPublic = true := by decide +kernel
    exact ih.append (flow_fragment checked ih.2)

private theorem public_cycle (n : Nat) (s t : CPU) (same : PublicFlow blockPublic s t) :
    TraceFlow (blockCycle n) s t blockPublic := by
  let math := blockInput ++ (blockAdd ++ blockMultiply ++ blockFold) ++ [repeatBlocks]
  have test := flow_fragment (ops := blocksGuard) (after := blockPublic) (by decide +kernel) same
  have arithmetic : flowChecked math blockPublic blockPublic = true := by decide +kernel
  have setup : TraceFlow (cycleSetup n) s t blockPublic := by
    by_cases isTail : n < 16
    · let a := execute blocksGuard s
      let b := execute blocksGuard t
      have clear : TraceFlow clearTail a b tailPublic :=
        flow_fragment (by decide +kernel) test.2
      have copied := public_copies n _ _ clear.2
      have selected : TraceFlow selectTail (execute (tailCopyCode n) (execute clearTail a))
          (execute (tailCopyCode n) (execute clearTail b)) blockPublic :=
        flow_fragment (by decide +kernel) copied.2
      rw [cycleSetup, if_pos isTail, prepareTailCode]
      exact test.append ((clear.append copied).append (by simpa only [execute_append] using selected))
    · simpa only [cycleSetup, if_neg isTail, List.append_nil] using test
  have whole := setup.append (flow_fragment arithmetic setup.2)
  simpa only [blockCycle, math, List.append_assoc] using whole

private theorem public_loop (n : Nat) (s t : CPU) (same : PublicFlow blockPublic s t) :
    TraceFlow (blockLoop n) s t blockPublic := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    by_cases empty : n = 0
    · rw [blockLoop, if_pos empty]
      exact ⟨rfl, same⟩
    · have one := public_cycle n s t same
      rw [blockLoop, if_neg empty]
      exact one.append (ih (n - 16) (by omega) _ _ one.2)

theorem blocks_public {s t : CPU} {base : Word} {left right : List (List Access)} {p q : Bool}
    (entryS : BlocksEntry s p) (entryT : BlocksEntry t q)
    (same : PublicFlow blockPublic s t) (controls : blocksCountWord s = blocksCountWord t)
    (a : BlocksReplay base s (blocksPath (blocksInputCount s)) left (execute (blocksPath (blocksInputCount s)) s))
    (b : BlocksReplay base t (blocksPath (blocksInputCount t)) right (execute (blocksPath (blocksInputCount t)) t)) :
    left = right := by
  have size : blocksInputCount s = blocksInputCount t := congrArg BitVec.toNat controls
  rw [a.observations_eq, b.observations_eq, ← size]
  let n := blocksInputCount s
  let frontRegs := blockPublic.filter (· != 12#5)
  have initial := flow_fragment (ops := blocksEnter) (after := frontRegs) (by decide +kernel) same
  obtain ⟨_, _, _, _, _, _, _, _, countS, _, _, _, _⟩ := enter_blocks s entryS.apart
  obtain ⟨_, _, _, _, _, _, _, _, countT, _, _, _, _⟩ := enter_blocks t entryT.apart
  have front : TraceFlow blocksEnter s t blockPublic := by
    exact ⟨initial.1, initial.2.pc, fun r hr => by
      by_cases ctrl : r = 12#5
      · subst r
        exact countS.trans (controls.trans countT.symm)
      · apply initial.2.regs
        exact List.mem_filter.mpr ⟨hr, by simp [ctrl]⟩⟩
  have main := public_loop n _ _ front.2
  have preFinish := front.append main
  have endFlow := flow_fragment (ops := blocksLeave) (after := []) (by decide +kernel) preFinish.2
  exact (preFinish.append endFlow).1

end Crypto.Poly1305.RISCV64
