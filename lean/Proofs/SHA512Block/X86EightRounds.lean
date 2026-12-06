import Proofs.SHA512Block.X86RoundGroup

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (DataState project)
open Crypto.Reference.SHA512Block (State round)

def RoundOp.destination : RoundOp → GPR
  | .move dst _ | .binary _ dst _ | .addIndexed dst _ _ | .rotate dst _ => dst

private theorem eval_memory (op : RoundOp) (s : DataState) :
    (op.eval s).mem = s.mem := by cases op <;> rfl

theorem eval_register (op : RoundOp) (s : DataState) (r : GPR)
    (kept : op.destination ≠ r) : (op.eval s).regs.get r = s.regs.get r := by
  cases op <;> simp_all [RoundOp.eval, RoundOp.destination, putWord, Regs.get_set_ne]

private theorem evalBlock_memory (ops : List (RoundOp × Nat)) (s : DataState) :
    (evalBlock ops s).mem = s.mem := by
  induction ops generalizing s with
  | nil => rfl
  | cons head rest ih => exact (ih (head.1.eval s)).trans (eval_memory head.1 s)

private theorem evalBlock_register (ops : List (RoundOp × Nat)) (s : DataState) (r : GPR)
    (kept : ops.all (fun p => decide (p.1.destination ≠ r)) = true) :
    (evalBlock ops s).regs.get r = s.regs.get r := by
  induction ops generalizing s with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at kept
    exact (ih (head.1.eval s) kept.2).trans (eval_register head.1 s r kept.1)

theorem groupRound_preserves (n : Fin 8) (s : Cpu) (live : s.ms = none) :
    let out := X86.run (instructions (groupRound n.val)) s
    out.ms = none ∧ (project out).mem = (project s).mem ∧
      (project out).regs.get .rsp = (project s).regs.get .rsp ∧
      (project out).regs.get .rcx = (project s).regs.get .rcx ∧
      (project out).regs.get .rbp = (project s).regs.get .rbp := by
  have forms : ∀ i : Fin 8, (groupRound i.val).all (fun p => p.1.supported) = true := by decide +kernel
  have pointers : ∀ i : Fin 8,
      ((groupRound i.val).all fun p => decide (p.1.destination ≠ .rsp)) = true ∧
      ((groupRound i.val).all fun p => decide (p.1.destination ≠ .rcx)) = true ∧
      ((groupRound i.val).all fun p => decide (p.1.destination ≠ .rbp)) = true := by decide +kernel
  obtain ⟨effect, running⟩ := round_block (groupRound n.val) s live (forms n)
  refine ⟨running, ?_⟩
  dsimp only
  rw [effect]
  exact ⟨evalBlock_memory _ _, evalBlock_register _ _ _ (pointers n).1,
    evalBlock_register _ _ _ (pointers n).2.1, evalBlock_register _ _ _ (pointers n).2.2⟩

theorem roleView_indexed (n : Nat) (s : DataState) (off : BitVec 64) :
    indexedWord (roleView n s) .rsp off = indexedWord s .rsp off ∧
      indexedWord (roleView n s) .rcx off = indexedWord s .rcx off := by
  have fixed : roundRole n .rsp = .rsp ∧ roundRole n .rcx = .rcx ∧ roundRole n .rbp = .rbp := by
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ _ ih => exact ih
  constructor <;> simp only [indexedWord, roleView_reg, fixed.1, fixed.2.1, fixed.2.2] <;> rfl

def eightRoundRun (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => X86.run (instructions (groupRound n)) (eightRoundRun s n)

def eightRoundRef (start : DataState) (s : State) : Nat → State
  | 0 => s
  | n + 1 =>
    let offset := BitVec.ofNat 64 (8 * n)
    round (indexedWord start .rsp offset) (indexedWord start .rcx offset) (eightRoundRef start s n)

theorem eightRoundRun_effect (s : Cpu) (live : s.ms = none) (n : Nat) (bound : n ≤ 8) :
    let out := eightRoundRun s n
    let start := project s
    workingState (roleView n (project out)) = eightRoundRef start (workingState start) n ∧
      out.ms = none ∧ (project out).mem = start.mem ∧
      (project out).regs.get .rsp = start.regs.get .rsp ∧
      (project out).regs.get .rcx = start.regs.get .rcx ∧
      (project out).regs.get .rbp = start.regs.get .rbp := by
  induction n with
  | zero => exact ⟨rfl, live, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have before := ih (by omega)
    let current := eightRoundRun s n
    let offset := BitVec.ofNat 64 (8 * n)
    let i : Fin 8 := ⟨n, by omega⟩
    have effect := groupRound_state i current before.2.1
    have frame := groupRound_preserves i current before.2.1
    have indexed := roleView_indexed n (project current) offset
    have load (base : GPR) (kept : (project current).regs.get base = (project s).regs.get base) :
        indexedWord (project current) base offset = indexedWord (project s) base offset := by
      have memory : (project current).mem = (project s).mem := before.2.2.1
      have index : (project current).regs.get .rbp = (project s).regs.get .rbp := before.2.2.2.2.2
      rw [indexedWord, indexedWord, kept, index, memory]
    refine ⟨?_, frame.1, frame.2.1.trans before.2.2.1,
      frame.2.2.1.trans before.2.2.2.1, frame.2.2.2.1.trans before.2.2.2.2.1,
      frame.2.2.2.2.trans before.2.2.2.2.2⟩
    refine effect.1.trans ?_
    have state : workingState (roleView n (project current)) =
        eightRoundRef (project s) (workingState (project s)) n := before.1
    change round (indexedWord (roleView n (project current)) .rsp offset)
      (indexedWord (roleView n (project current)) .rcx offset) (workingState (roleView n (project current))) = _
    rw [indexed.1, indexed.2, load .rsp before.2.2.2.1, load .rcx before.2.2.2.2.1, state]
    rfl

theorem eightRoundRun_keeps_reg (s : Cpu) (live : s.ms = none) (n : Nat) (bound : n ≤ 8)
    (r : GPR) (kept : ∀ i : Fin 8, (groupRound i.val).all
      (fun op => decide (op.1.destination ≠ r)) = true) :
    (eightRoundRun s n).regs.get r = s.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := eightRoundRun s n
    let i : Fin 8 := ⟨n, by omega⟩
    have forms : ∀ i : Fin 8, (groupRound i.val).all (fun p => p.1.supported) = true := by decide +kernel
    have awake := (eightRoundRun_effect s live n (by omega)).2.1
    have effect := (round_block (groupRound i.val) mid awake (forms i)).1
    change (project (run (instructions (groupRound i.val)) mid)).regs.get r = s.regs.get r
    rw [effect]
    exact (evalBlock_register _ _ _ (kept i)).trans (ih (by omega))

end Crypto.SHA512Block.X86_64
