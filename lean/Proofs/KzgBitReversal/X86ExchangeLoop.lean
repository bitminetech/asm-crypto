import Proofs.KzgBitReversal.X86Exchange

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)

def exchangeCode : Nat → List Instr
  | 0 => []
  | n + 1 => exchange ++ exchangeCode n

def exchangeMemory : Nat → Mem → Val → Val → Mem
  | 0, m, _, _ => m
  | n + 1, m, a, b => exchangeMemory n (exchangeWord m a b) (a + 8) (b + 8)

structure ExchangeResult (s out : Cpu) (n : Nat) : Prop where
  memory : out.mem = exchangeMemory n s.mem (s.regs.get .rsi) (s.regs.get .rdi)
  pc : out.rip = s.rip + if n = 0 then 0#64 else 26#64
  live : out.ms = none
  left : out.regs.get .rsi = s.regs.get .rsi + BitVec.ofNat 64 (8 * n)
  right : out.regs.get .rdi = s.regs.get .rdi + BitVec.ofNat 64 (8 * n)
  done : out.regs.get .rcx = 0#64
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → out.regs.get r = s.regs.get r

private theorem subtract_count (n : Nat) :
    BitVec.ofNat 64 (8 * (n + 1)) - 8#64 = BitVec.ofNat 64 (8 * n) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem last_exchange (n : Nat) (fits : 8 * (n + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (8 * (n + 1)) = 8#64 ↔ n = 0 := by
  constructor
  · intro equality
    have same := congrArg BitVec.toNat equality
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at same
    omega
  · rintro rfl
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem exchange_loop (n : Nat) (s : Cpu) (live : s.ms = none) (legal : canonical s.rip = true)
    (fits : 8 * n < 2 ^ 64) (remaining : s.regs.get .rcx = BitVec.ofNat 64 (8 * n)) :
    ExchangeResult s (execute (exchangeCode n) s) n := by
  induction n generalizing s with
  | zero =>
    have empty : execute (exchangeCode 0) s = s := rfl
    rw [empty]
    exact ⟨rfl, (BitVec.add_zero _).symm, live, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm,
      remaining, fun _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    let next := execute exchange s
    obtain ⟨regs, memory, pc, active⟩ := exchange_effect s live legal
    change next.rip = _ at pc
    have left : next.regs.get .rsi = s.regs.get .rsi + 8#64 := by
      rw [regs]
      simp (config := {decide := true}) [Regs.get_set_ne]
    have right : next.regs.get .rdi = s.regs.get .rdi + 8#64 := by
      rw [regs]
      simp (config := {decide := true}) [Regs.get_set_ne]
    have count : next.regs.get .rcx = BitVec.ofNat 64 (8 * n) := by
      rw [regs, Regs.get_set_same, remaining, subtract_count]
    have unaffected (r : GPR) (a : r ≠ .rax) (b : r ≠ .rdx) (c : r ≠ .rsi) (d : r ≠ .rdi) (e : r ≠ .rcx) :
        next.regs.get r = s.regs.get r := by
      rw [regs]
      simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e]
    rw [exchangeCode, execute_append]
    by_cases last : n = 0
    · subst n
      have empty : execute (exchangeCode 0) next = next := rfl
      rw [empty]
      exact ⟨memory, by simp [pc, remaining], active, left, right, count, unaffected⟩
    · have no : s.regs.get .rcx ≠ 8#64 := by
        rw [remaining]
        exact mt (last_exchange n fits).mp last
      have again : next.rip = s.rip := by simp [pc, no]
      have tail := ih next active (by rwa [again]) (by omega) count
      refine ⟨?_, ?_, tail.live, ?_, ?_, tail.done,
        fun r a b c d e => (tail.kept r a b c d e).trans (unaffected r a b c d e)⟩
      · rw [tail.memory, memory, left, right, exchangeMemory]
        rfl
      · rw [tail.pc, again]
        simp [last]
      · rw [tail.left, left, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]
      · rw [tail.right, right, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]

private theorem next_word (base : Val) (rowStart start : Nat) :
    (base + BitVec.ofNat 64 (rowStart + start)) + 8 =
      base + BitVec.ofNat 64 (rowStart + (start + 8)) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem exchange_memory_byte {bits stride : Nat} (base : Address) (m : Mem)
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) (i j : Index bits) (different : i ≠ j)
    (n start : Nat) (inside : start + 8 * n ≤ stride) (row : Index bits) (byte : Fin stride) :
    (exchangeMemory n m (base + BitVec.ofNat 64 (i.val * stride + start))
      (base + BitVec.ofNat 64 (j.val * stride + start))).read (address base row byte) =
      if start ≤ byte.val ∧ byte.val < start + 8 * n then
        if row = i then m.read (address base j byte)
        else if row = j then m.read (address base i byte)
        else m.read (address base row byte)
      else m.read (address base row byte) := by
  induction n generalizing start m row with
  | zero =>
    have impossible : ¬(start ≤ byte.val ∧ byte.val < start + 8 * 0) := by omega
    simp [exchangeMemory, impossible]
  | succ n ih =>
    rw [exchangeMemory, next_word, next_word, ih _ _ (by omega)]
    have head (target : Index bits) :=
      exchange_at_byte base (byteView m) fits i j different start (by omega) target byte
    unfold exchangeAt at head
    simp only [← exchange_byteview, Crypto.X86_64.byteView_read] at head
    by_cases inTail : start + 8 ≤ byte.val ∧ byte.val < start + 8 + 8 * n
    · have insideAll : start ≤ byte.val ∧ byte.val < start + 8 * (n + 1) := by omega
      have outsideHead : ¬(start ≤ byte.val ∧ byte.val < start + 8) := by omega
      simp only [if_pos inTail, if_pos insideAll, head, if_neg outsideHead]
    · rw [if_neg inTail, head]
      by_cases inHead : start ≤ byte.val ∧ byte.val < start + 8
      · have insideAll : start ≤ byte.val ∧ byte.val < start + 8 * (n + 1) := by omega
        rw [if_pos inHead, if_pos insideAll]
      · have outsideAll : ¬(start ≤ byte.val ∧ byte.val < start + 8 * (n + 1)) := by omega
        rw [if_neg inHead, if_neg outsideAll]

open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Crypto.X86_64 (byteView byteView_read)

private theorem exchange_word_outside (m : Mem) (a b p : Val)
    (left : ∀ k : Fin 8, p ≠ a + BitVec.ofNat 64 k.val)
    (right : ∀ k : Fin 8, p ≠ b + BitVec.ofNat 64 k.val) :
    (exchangeWord m a b).read p = m.read p := by
  rw [← byteView_read, exchange_byteview]
  exact Crypto.KzgBitReversal.exchange_word_outside (byteView m) a b p left right

private theorem next_address (base : Val) (rowStart start : Nat) :
    (base + BitVec.ofNat 64 (rowStart + start)) + 8 =
      base + BitVec.ofNat 64 (rowStart + (start + 8)) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem exchange_memory_outside {bits stride : Nat} (base : Val) (m : Mem)
    (valid : (arena base bits stride).Valid) (i j : Index bits) (n start : Nat)
    (inside : start + 8 * n ≤ stride) (p : Val) (outside : ¬(arena base bits stride).Contains p) :
    (exchangeMemory n m (base + BitVec.ofNat 64 (i.val * stride + start))
      (base + BitVec.ofNat 64 (j.val * stride + start))).read p = m.read p := by
  induction n generalizing m start with
  | zero => rfl
  | succ n ih =>
    rw [exchangeMemory, next_address, next_address, ih _ _ (by omega)]
    have disjoint (row : Index bits) (k : Fin 8) :
        p ≠ (base + BitVec.ofNat 64 (row.val * stride + start)) + BitVec.ofNat 64 k.val := by
      intro same
      apply outside
      rw [same, ← address_next row start k.val (by have := k.isLt; omega)]
      exact address_in_arena valid row _
    exact exchange_word_outside _ _ _ p (disjoint i) (disjoint j)

end Crypto.KzgBitReversal.X86_64
