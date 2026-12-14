import Proofs.BlsFp12Frobenius.X86Addresses
import Proofs.BlsFp12Conjugate.X86CopyStep
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.X86_64.Memory64

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)
open Crypto.BlsFp12Conjugate.X86_64 (copyWord)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)

def src (s : Cpu) : Val := s.regs.get .rcx
def dst (s : Cpu) : Val := s.regs.get .rdx

structure Copied (s out : Cpu) (n : Nat) : Prop where
  memory : byteView out.mem = copyWords (byteView s.mem) (dst s) (src s) n
  pc : out.rip = s.rip + BitVec.ofNat 64 (14 * n)
  source : src out = src s + BitVec.ofNat 64 (8 * n)
  target : dst out = dst s + BitVec.ofNat 64 (8 * n)
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp
  dstSaved : out.regs.get .rbx = s.regs.get .rbx
  srcSaved : out.regs.get .rbp = s.regs.get .rbp
  loopSaved : ∀ r, r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 → out.regs.get r = s.regs.get r

private theorem copy_word_keeps_loop (s : Cpu) (live : s.ms = none) (r : GPR)
    (member : r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15) :
    (execute copyWord s).regs.get r = s.regs.get r := by
  rcases member with rfl | rfl | rfl | rfl <;>
    simp only [copyWord, execute, List.foldl_cons, List.foldl_nil] <;>
    rw [step_mov_reg_mem .q .rax _ live rfl, step_mov_mem_reg .q _ .rax (by exact live) rfl,
      lea_reg _ .rcx .rcx 8 4 (by exact live), lea_reg _ .rdx .rdx 8 4 (by exact live)] <;>
    simp (config := {decide := true}) [Regs.get_set_ne]

set_option maxRecDepth 10000 in
theorem copy_prefix (s : Cpu) (live : s.ms = none)
    (d : (copiedRegion (dst s) 6).Valid) (r : (copiedRegion (src s) 6).Valid)
    (shares : dst s = src s ∨ (copiedRegion (dst s) 6).Disjoint (copiedRegion (src s) 6))
    (n : Nat) (fits : n ≤ 6) :
    Copied s (execute (List.replicate n copyWord).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [execute], by simp [execute], by simp [execute], live, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := execute (List.replicate n copyWord).flatten s
    have earlier := ih (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change Copied s (execute copyWord mid) (n + 1)
    obtain ⟨memory, source, target, pc, running, stack, left, right⟩ := Crypto.BlsFp12Conjugate.X86_64.copy_word mid earlier.live
    change src (execute copyWord mid) = src mid + 8#64 at source
    change dst (execute copyWord mid) = dst mid + 8#64 at target
    refine ⟨?_, ?_, ?_, ?_, running, stack.trans earlier.stack, left.trans earlier.dstSaved,
      right.trans earlier.srcSaved, fun r hr => (copy_word_keeps_loop mid earlier.live r hr).trans (earlier.loopSaved r hr)⟩
    · rw [memory, byteView_write64, byteView_read64]
      change (byteView mid.mem).write64 (dst mid) ((byteView mid.mem).read64 (src mid)) = _
      rw [earlier.source, earlier.target, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) (by omega)]
      rfl
    · rw [pc, earlier.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [source, earlier.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [target, earlier.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsFp12Frobenius.X86_64
