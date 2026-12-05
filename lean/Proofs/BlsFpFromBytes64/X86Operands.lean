import Proofs.BlsFpFromBytes64.X86Frame
import Proofs.BlsFpFromBytes64.LoadMemory

namespace Crypto.BlsFpFromBytes64.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Kzg.FrFromDigest.X86_64 (stagedWord)
open Crypto.Kzg.FrFromDigest (decodeWord)

def operandsAfter (s : Cpu) (count : Nat) : Cpu := (List.range count).foldl stagedLimb s

theorem operands_next (s : Cpu) (n : Nat) :
    operandsAfter s (n + 1) = stagedLimb (operandsAfter s n) n := by
  rw [operandsAfter, List.range_succ, List.foldl_append]
  rfl

theorem operands_live (s : Cpu) (n : Nat) : (operandsAfter s n).ms = s.ms := by
  induction n with
  | zero => rfl
  | succ n ih => rw [operands_next, staged_limb_live, ih]

theorem operands_stack (s : Cpu) (n : Nat) : (operandsAfter s n).regs.get .rsp = s.regs.get .rsp := by
  induction n with
  | zero => rfl
  | succ n ih => rw [operands_next, staged_limb_stack, ih]

theorem operands_source (s : Cpu) (n : Nat) : (operandsAfter s n).regs.get .rsi = s.regs.get .rsi := by
  induction n with
  | zero => rfl
  | succ n ih => rw [operands_next, staged_limb_source, ih]

theorem operands_destination (s : Cpu) (n : Nat) : (operandsAfter s n).regs.get .rbx = s.regs.get .rbx := by
  induction n with
  | zero => rfl
  | succ n ih => rw [operands_next, staged_limb_destination, ih]

structure LoadWindow (s : Cpu) : Prop where
  input : (⟨s.regs.get .rsi, 64⟩ : Region).Valid
  localArea : (⟨s.regs.get .rsp, 96⟩ : Region).Valid
  separate : (⟨s.regs.get .rsp, 96⟩ : Region).Disjoint ⟨s.regs.get .rsi, 64⟩

theorem operand_memory (s : Cpu) (window : LoadWindow s) (n : Nat) (count : n ≤ 8) :
    byteView (operandsAfter s n).mem = encodedLocals (byteView s.mem) (s.regs.get .rsi) (s.regs.get .rsp) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [operands_next]
    have previous := ih (by omega)
    change byteView ((operandsAfter s n).mem.writeSize .q
      ((operandsAfter s n).regs.get .rsp + BitVec.ofNat 64 (8 * n))
      (decodeWord (byteView (operandsAfter s n).mem)
        ((operandsAfter s n).regs.get .rsi + BitVec.ofNat 64 (56 - 8 * n)))) = _
    rw [byteView_write64, previous, operands_source, operands_stack,
      encoded_reads_source _ _ _ window.input window.localArea window.separate n (56 - 8 * n)
        (by omega) (by omega)]
    simp only [encodedLocals, Crypto.HMACSHA256.ARM64.writeWords, limbWord,
      if_pos (show n < 8 by omega)]

theorem operands_body (s : Cpu) (live : s.ms = none) :
    execute loadInput s = execute clearUpper (operandsAfter s 8) := by
  rw [loadInput, execute_append, staged_limbs_effect _ _ live]
  rfl

end Crypto.BlsFpFromBytes64.X86_64
