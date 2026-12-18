import Proofs.BlsMillerAdd.X86Round
import Proofs.X86_64.Memory64

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000
namespace Crypto.BlsMillerAdd.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion source_word)

structure CopyPointers (s out : Cpu) (total n : Nat) : Prop where
  source : out.regs.get .rsi = s.regs.get .rsi + BitVec.ofNat 64 (8*n)
  target : out.regs.get .rdi = s.regs.get .rdi + BitVec.ofNat 64 (8*n)
  counter : out.regs.get .rcx = BitVec.ofNat 64 (total-n)
  memory : byteView out.mem = copyWords (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) n
  pc : out.rip = s.rip + (if n = total then 18#64 else 0#64)
  live : out.ms = none
  kept : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → out.regs.get r = s.regs.get r

def copyRounds (s : Cpu) : Nat → Cpu
  | 0 => s
  | j+1 => execute copyCycle (copyRounds s j)

theorem copy_rounds (s : Cpu) (total : Nat) (size : total = 24 ∨ total = 36) (started : s.regs.get .rcx = BitVec.ofNat 64 total) (live : s.ms = none)
    (target : canonical s.rip = true)
    (d : (copiedRegion (s.regs.get .rdi) total).Valid) (r : (copiedRegion (s.regs.get .rsi) total).Valid)
    (separate : (copiedRegion (s.regs.get .rdi) total).Disjoint (copiedRegion (s.regs.get .rsi) total))
    (n : Nat) (fit : n ≤ total) : CopyPointers s (copyRounds s n) total n := by
  induction n with
  | zero => exact ⟨by simp [copyRounds], by simp [copyRounds], started, rfl, by simp [copyRounds,show 0 ≠ total by omega], live, fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    let mid := copyRounds s n
    have next := ih (by omega)
    have n_lt : n < total := by omega
    have atPc : mid.rip = s.rip := by simpa only [if_neg (by omega : n ≠ total), BitVec.add_zero] using next.pc
    let body := execute copyBody mid
    have advance := copy_body_effect mid next.live
    have back : body.rip - 14#64 = s.rip := by rw [advance.pc, BitVec.add_sub_cancel, atPc]
    have last := copy_latch body advance.live (back.symm ▸ target)
    let out := execute [copyDecrement, copyBranch] body
    have countEquals := (advance.kept .rcx (by simp)).trans next.counter
    have count := loop_count total size ⟨n,n_lt⟩
    change CopyPointers s (execute copyCycle mid) total (n+1)
    rw [loop_split, execute_append]
    refine ⟨?_, ?_, ?_, ?_, ?_, last.2.2.2.1, ?_⟩
    · rw [last.2.2.2.2 .rsi (by decide), advance.src, next.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [last.2.2.2.2 .rdi (by decide), advance.dst, next.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [last.2.1, copyNextCount, countEquals]
      exact count.1
    · rw [last.2.2.1, advance.memory, byteView_write64, byteView_read64]
      rw [next.target, next.source, next.memory, source_word _ _ _ _ _ _ d r (.inr separate) (Nat.le_refl _) n_lt]
      rfl
    · rw [last.1, copyNextCount, countEquals, count.2]
      change (if decide (n + 1 = total) = true then body.rip + 4#64 else body.rip - 14#64) = _
      by_cases endLoop : n + 1 = total
      · have bodyPc : body.rip = s.rip + 14#64 := advance.pc.trans (congrArg (· + 14#64) atPc)
        simp only [endLoop, decide_true, if_true, bodyPc, BitVec.add_assoc]
        rfl
      · simp only [endLoop, decide_false, Bool.false_eq_true, if_false, back, BitVec.add_zero]
    · intro r hA hC hD hN
      have apart : r ∉ [GPR.rax, .rsi, .rdi] := by simp [hA,hC,hD]
      exact (last.2.2.2.2 r hN).trans ((advance.kept r apart).trans (next.kept r hA hC hD hN))

#print axioms copy_rounds

end Crypto.BlsMillerAdd.X86_64
