import Proofs.BlsFp12Conjugate.X86Copy
import Proofs.BlsFp6MulVStandard.Code

namespace Crypto.BlsFp6MulVStandard.X86_64

open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFp12Conjugate.X86_64 (Copied src dst)
open Crypto.BlsFp12Conjugate (copiedRegion source_word copyWords)
open X86
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

private theorem copy_word_with_status (s : Cpu) (live : s.ms = none) :
    let out := execute copyWord s
    out.mem = s.mem.writeSize .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rcx)) ∧
    out.regs.get .rcx = s.regs.get .rcx + 8#64 ∧ out.regs.get .rdx = s.regs.get .rdx + 8#64 ∧
    out.rip = s.rip + 14#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .rbp = s.regs.get .rbp ∧
    out.regs.get .rax = s.regs.get .rax := by
  simp only [copyWord, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .r8 _ live rfl, step_mov_mem_reg .q _ .r8 (by exact live) rfl,
    lea_reg _ .rcx .rcx 8 4 (by exact live), lea_reg _ .rdx .rdx 8 4 (by exact live)]
  simp (config := {decide := true}) [Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, fromReg,
    Value.writeView_q, Regs.get_set_ne, live, BitVec.add_assoc]


set_option maxRecDepth 10000 in
theorem copy_prefix (s : Cpu) (live : s.ms = none)
    (d : (copiedRegion (dst s) 12).Valid) (r : (copiedRegion (src s) 12).Valid)
    (shares : dst s = src s ∨ (copiedRegion (dst s) 12).Disjoint (copiedRegion (src s) 12))
    (n : Nat) (fits : n ≤ 12) :
    Copied s (execute (List.replicate n copyWord).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [execute], by simp [execute], by simp [execute], live, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := execute (List.replicate n copyWord).flatten s
    have earlier := ih (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change Copied s (execute copyWord mid) (n + 1)
    obtain ⟨memory, source, target, pc, running, stack, left, right, _⟩ := copy_word_with_status mid earlier.live
    change src (execute copyWord mid) = src mid + 8#64 at source
    change dst (execute copyWord mid) = dst mid + 8#64 at target
    refine ⟨?_, ?_, ?_, ?_, running, stack.trans earlier.stack, left.trans earlier.dstSaved,
      right.trans earlier.srcSaved⟩
    · rw [memory, byteView_write64, byteView_read64]
      change (byteView mid.mem).write64 (dst mid) ((byteView mid.mem).read64 (src mid)) = _
      rw [earlier.source, earlier.target, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) (by omega)]
      rfl
    · rw [pc, earlier.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [source, earlier.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [target, earlier.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

theorem copy_status (s : Cpu) (live : s.ms = none)
    (d : (copiedRegion (dst s) 12).Valid) (r : (copiedRegion (src s) 12).Valid)
    (shares : dst s = src s ∨ (copiedRegion (dst s) 12).Disjoint (copiedRegion (src s) 12))
    (n : Nat) (fits : n ≤ 12) : (execute (List.replicate n copyWord).flatten s).regs.get .rax = s.regs.get .rax := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := execute (List.replicate n copyWord).flatten s
    have pre : mid.ms = none := (copy_prefix s live d r shares n (by omega)).live
    obtain ⟨_, _, _, _, _, _, _, _, unchanged⟩ := copy_word_with_status mid pre
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, execute_append]
    exact unchanged.trans (ih (by omega))

end Crypto.BlsFp6MulVStandard.X86_64
