import Proofs.BlsFpSqrt.X86CompareWord
import Proofs.BlsFpSqrt.Words
import Proofs.BlsFpAdd.X86Code

namespace Crypto.BlsFpSqrt.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append lea_word_effect)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

def repetitions : Nat → List Instr
  | 0 => []
  | n + 1 => repetitions n ++ compareWord

def accumulate (mem : Mem) (left right seed : Val) : Nat → Val
  | 0 => seed
  | n + 1 =>
    let off := BitVec.ofNat 64 (8 * n)
    accumulate mem left right seed n ||| (mem.readSize .q (left + off) ^^^ mem.readSize .q (right + off))

structure Scanned (s out : Cpu) (n : Nat) : Prop where
  live : out.ms = s.ms
  pc : out.rip = s.rip + BitVec.ofNat 64 (17 * n)
  memory : out.mem = s.mem
  stack : out.regs.get .rsp = s.regs.get .rsp
  destination : out.regs.get .rbx = s.regs.get .rbx
  source : out.regs.get .rbp = s.regs.get .rbp
  left : out.regs.get .rcx = s.regs.get .rcx + BitVec.ofNat 64 (8 * n)
  right : out.regs.get .rdx = s.regs.get .rdx + BitVec.ofNat 64 (8 * n)
  difference : out.regs.get .rax = accumulate s.mem (s.regs.get .rcx) (s.regs.get .rdx) (s.regs.get .rax) n

theorem scan (n : Nat) (s : Cpu) (live : s.ms = none) : Scanned s (execute (repetitions n) s) n := by
  induction n with
  | zero =>
    exact ⟨rfl, by simp [repetitions, execute], rfl, rfl, rfl, rfl,
      by simp [repetitions, execute], by simp [repetitions, execute], rfl⟩
  | succ n ih =>
    let mid := execute (repetitions n) s
    have before : Scanned s mid n := ih
    have after := compare_word mid (before.live.trans live)
    rw [repetitions, execute_append]
    refine ⟨after.live.trans before.live, ?_, after.memory.trans before.memory,
      after.stack.trans before.stack, after.destination.trans before.destination,
      after.source.trans before.source, ?_, ?_, ?_⟩
    · rw [after.pc, before.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [after.left, before.left, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [after.right, before.right, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [after.difference, before.difference, before.memory, before.left, before.right]
      rfl

theorem accumulate_six (mem : Mem) (left right : Val) :
    accumulate mem left right 0#64 6 =
      differences (readWords (byteView mem) left) (readWords (byteView mem) right) := by
  simp [accumulate, differences, readWords, byteView_read64]

end Crypto.BlsFpSqrt.X86_64
