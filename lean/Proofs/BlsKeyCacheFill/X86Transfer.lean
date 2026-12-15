import Proofs.BlsKeyCacheFill.X86CompareAll
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsFp2Neg.X86Entry
import X86.Theorems

namespace Crypto.BlsKeyCacheFill.X86_64
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def copyWord : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rcx 0)), 3⟩,
   ⟨.mov .q (.mem (fromReg .rdx 0)) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩, ⟨.lea .q .rdx (fromReg .rdx 8), 4⟩]

theorem copy_word (s : Cpu) (live : s.ms = none) :
    let out := execute copyWord s
    out.mem = s.mem.writeSize .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rcx)) ∧
    out.regs.get .rcx = s.regs.get .rcx + 8#64 ∧ out.regs.get .rdx = s.regs.get .rdx + 8#64 ∧
    out.rip = s.rip + 14#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .rbp = s.regs.get .rbp ∧
    out.regs.get .r12 = s.regs.get .r12 ∧
    out.regs.get .r13 = s.regs.get .r13 ∧
    out.regs.get .r14 = s.regs.get .r14 ∧
    out.regs.get .r15 = s.regs.get .r15 ∧
    out.regs.get .r8 = s.regs.get .r8 := by
  simp only [copyWord, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl, step_mov_mem_reg .q _ .rax (by exact live) rfl,
    lea_reg _ .rcx .rcx 8 4 (by exact live), lea_reg _ .rdx .rdx 8 4 (by exact live)]
  simp (config := {decide := true}) [Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, fromReg,
    Value.writeView_q, Regs.get_set_ne, live, BitVec.add_assoc]


open X86
open Crypto.ChaCha20.X86_64 (execute)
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
  keepr12 : out.regs.get .r12 = s.regs.get .r12
  keepr13 : out.regs.get .r13 = s.regs.get .r13
  keepr14 : out.regs.get .r14 = s.regs.get .r14
  keepr15 : out.regs.get .r15 = s.regs.get .r15
  keepr8 : out.regs.get .r8 = s.regs.get .r8

set_option maxRecDepth 10000 in
theorem copy_prefix {size : Nat} (s : Cpu) (live : s.ms = none)
    (d : (copiedRegion (dst s) size).Valid) (r : (copiedRegion (src s) size).Valid)
    (shares : dst s = src s ∨ (copiedRegion (dst s) size).Disjoint (copiedRegion (src s) size))
    (n : Nat) (fits : n ≤ size) :
    Copied s (execute (List.replicate n copyWord).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [execute], by simp [execute], by simp [execute], live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := execute (List.replicate n copyWord).flatten s
    have earlier := ih (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change Copied s (execute copyWord mid) (n + 1)
    obtain ⟨memory, source, target, pc, running, stack, left, right, kr12, kr13, kr14, kr15, kr8⟩ := copy_word mid earlier.live
    change src (execute copyWord mid) = src mid + 8#64 at source
    change dst (execute copyWord mid) = dst mid + 8#64 at target
    refine ⟨?_, ?_, ?_, ?_, running, stack.trans earlier.stack, left.trans earlier.dstSaved,
      right.trans earlier.srcSaved,
      kr12.trans earlier.keepr12, kr13.trans earlier.keepr13, kr14.trans earlier.keepr14, kr15.trans earlier.keepr15, kr8.trans earlier.keepr8⟩
    · rw [memory, byteView_write64, byteView_read64]
      change (byteView mid.mem).write64 (dst mid) ((byteView mid.mem).read64 (src mid)) = _
      rw [earlier.source, earlier.target, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) (by omega)]
      rfl
    · rw [pc, earlier.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [source, earlier.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [target, earlier.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsKeyCacheFill.X86_64
