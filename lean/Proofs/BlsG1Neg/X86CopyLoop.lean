import Proofs.BlsG1Neg.X86CopyWord

namespace Crypto.BlsG1Neg.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def copySequence (n : Nat) : List Instr := (List.replicate n copyWord).flatten

def copiedMemory : Nat → Mem → Val → Val → Mem
  | 0, memory, _, _ => memory
  | n + 1, memory, src, dst =>
      copiedMemory n (memory.writeSize .q dst (memory.readSize .q src)) (src + 8#64) (dst + 8#64)

structure CopyOutcome (n : Nat) (s t : Cpu) : Prop where
  memory : t.mem = copiedMemory n s.mem (s.regs.get .rcx) (s.regs.get .rdx)
  pc : t.rip = s.rip + BitVec.ofNat 64 (14 * n)
  source : t.regs.get .rcx = s.regs.get .rcx + BitVec.ofNat 64 (8 * n)
  target : t.regs.get .rdx = s.regs.get .rdx + BitVec.ofNat 64 (8 * n)
  live : t.ms = none
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r

set_option maxRecDepth 8192 in
theorem copy_sequence (n : Nat) (s : Cpu) (live : s.ms = none) :
    CopyOutcome n s (execute (copySequence n) s) := by
  induction n generalizing s with
  | zero =>
    exact ⟨rfl, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, live,
      fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let next := copyWordState s
    obtain ⟨source, destination, pc, nextLive, kept⟩ := copy_word_public s
    have tail := ih next (nextLive.trans live)
    rw [show copySequence (n + 1) = copyWord ++ copySequence n by simp [copySequence, List.replicate_succ],
      execute_append, copy_word_effect s live]
    refine ⟨?_, ?_, ?_, ?_, tail.live, ?_⟩
    · rw [tail.memory, source, destination]
      rfl
    · rw [tail.pc, pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (14#64)]
    · rw [tail.source, source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]
    · rw [tail.target, destination, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]
    · intro r a b c
      exact (tail.kept r a b c).trans (kept r a b c)

end Crypto.BlsG1Neg.X86_64
