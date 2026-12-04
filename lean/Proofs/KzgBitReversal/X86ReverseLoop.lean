import Proofs.KzgBitReversal.X86Reverse
import Proofs.KzgCellIndices.IndexWord

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def reverseCode : Nat → List Instr
  | 0 => reverseGuard
  | n + 1 => reverseStep ++ reverseCode n

structure ReverseKeeps (s out : Cpu) : Prop where
  memory : out.mem = s.mem
  live : out.ms = none
  regs : ∀ r : GPR, r ≠ .rax → r ≠ .r15 → r ≠ .rcx → r ≠ .rdx → out.regs.get r = s.regs.get r

structure ReverseOutcome (s out : Cpu) (n : Nat) : Prop where
  accumulator : out.regs.get .r15 = reverseWordLoop n (s.regs.get .rax) (s.regs.get .r15)
  pc : out.rip = s.rip + 23#64
  keeps : ReverseKeeps s out

theorem reverse_back (s : Cpu) (target : Val) (live : s.ms = none)
    (destination : s.rip + 2#64 + (-23#64) = target) (legal : canonical target = true) :
    step reverseBack s = s.setRip target := by
  rw [reverseBack, step_jmp_rel _ live (by rwa [destination]), destination]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem reverse_loop (n : Nat) (s : Cpu) (live : s.ms = none)
    (fits : n < 2 ^ 64) (count : s.regs.get .rcx = BitVec.ofNat 64 n)
    (resume : canonical s.rip = true) (finish : canonical (s.rip + 23#64) = true) :
    ReverseOutcome s (execute (reverseCode n) s) n := by
  induction n generalizing s with
  | zero =>
    obtain ⟨regs, memory, live', pc⟩ := reverse_guard_effect s live finish
    refine ⟨?_, ?_, ⟨memory, live', ?_⟩⟩
    · change (execute reverseGuard s).regs.get .r15 = _
      rw [regs]
      rfl
    · change (execute reverseGuard s).rip = _
      have zero : s.regs.get .rcx = 0#64 := count
      rw [pc, if_pos zero]
      rfl
    · intro r _ _ _ _
      change (execute reverseGuard s).regs.get r = _
      rw [regs]
  | succ n ih =>
    obtain ⟨subtract, positive, _⟩ := Crypto.KzgCellIndices.count_successor n fits
    have nonzero : s.regs.get .rcx ≠ 0#64 := fun zero => positive (count.symm.trans zero)
    let guard := execute reverseGuard s
    let prepared := execute reverseData guard
    let next := step reverseBack prepared
    obtain ⟨guardRegs, guardMem, guardLive, guardPC⟩ := reverse_guard_effect s live finish
    obtain ⟨source, lowBit, counter, pc, memory, ready, saved⟩ := reverse_data guard guardLive
    have jump : prepared.rip + 2#64 + (-23#64) = s.rip := by
      rw [pc, guardPC, if_neg nonzero]
      simp only [BitVec.add_assoc]
      change s.rip + (5#64 + (16#64 + (2#64 + (-23#64)))) = s.rip
      rw [show (5#64 + (16#64 + (2#64 + (-23#64)))) = 0#64 by decide +kernel, BitVec.add_zero]
    have state : next = prepared.setRip s.rip := reverse_back prepared s.rip ready jump resume
    have nextPC : next.rip = s.rip := by rw [state]; rfl
    have nextCount : next.regs.get .rcx = BitVec.ofNat 64 n := by
      rw [state]
      change prepared.regs.get .rcx = _
      rw [counter, guardRegs, count, subtract]
    have nextSource : next.regs.get .rax = s.regs.get .rax >>> (1 : Nat) := by
      rw [state]
      change prepared.regs.get .rax = _
      rw [source, guardRegs]
    have nextAccum : next.regs.get .r15 = appendBit (s.regs.get .rax) (s.regs.get .r15) := by
      rw [state]
      change prepared.regs.get .r15 = _
      rw [lowBit, guardRegs]
    have nextMem : next.mem = s.mem := by rw [state]; exact memory.trans guardMem
    have nextLive : next.ms = none := by rw [state]; exact ready
    have nextRegs (r : GPR) (a : r ≠ .rax) (b : r ≠ .r15) (c : r ≠ .rcx) (d : r ≠ .rdx) :
        next.regs.get r = s.regs.get r := by
      rw [state]
      change prepared.regs.get r = _
      rw [saved r a b c d, guardRegs]
    have tail := ih next nextLive (by omega) nextCount (by rwa [nextPC]) (by rwa [nextPC])
    have body : execute reverseStep s = next := by
      rw [data_partition, execute_append, execute_append]
      rfl
    rw [reverseCode, execute_append, body]
    refine ⟨?_, tail.pc.trans (congrArg (· + 23#64) nextPC),
      ⟨tail.keeps.memory.trans nextMem, tail.keeps.live, ?_⟩⟩
    · rw [tail.accumulator, nextSource, nextAccum]
      rfl
    · intro r a b c d
      exact (tail.keeps.regs r a b c d).trans (nextRegs r a b c d)

end Crypto.KzgBitReversal.X86_64
