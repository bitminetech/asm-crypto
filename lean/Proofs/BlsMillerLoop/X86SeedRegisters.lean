import Proofs.BlsMillerLoop.X86Sites
import Proofs.BlsFp12CyclotomicPow.X86ZeroReplay
import Proofs.BlsFp12Conjugate.X86Copy

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord copy_one_effect zeroWord zero_prefix zero_word)

theorem xy_word_keep (s : Cpu) (live : s.ms = none) :
    let t := execute copyWord s
    t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧ Carried s t := by
  change (execute BlsFp12Conjugate.X86_64.copyWord s).ms = none ∧
    (execute BlsFp12Conjugate.X86_64.copyWord s).regs.get .rsp = s.regs.get .rsp ∧
    Carried s (execute BlsFp12Conjugate.X86_64.copyWord s)
  simp only [BlsFp12Conjugate.X86_64.copyWord, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl, step_mov_mem_reg .q _ .rax (by exact live) rfl,
    lea_reg _ .rcx .rcx 8 4 (by exact live), lea_reg _ .rdx .rdx 8 4 (by exact live)]
  exact ⟨live,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem xy_keep (s : Cpu) (live : s.ms = none) (n : Nat) :
    let t := execute (List.replicate n copyWord).flatten s
    t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧ Carried s t := by
  induction n with
  | zero => exact ⟨live,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  | succ n ih =>
    simp only [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,
      List.append_nil,execute_append]
    have h := xy_word_keep _ ih.1
    exact ⟨h.1,h.2.1.trans ih.2.1,ih.2.2.trans h.2.2⟩

theorem copies_register (s : Cpu) (live : s.ms = none) (n : Nat) (r : GPR) (different : r ≠ .rax) :
    let out := execute ((List.range n).map copyOneWord).flatten s
    out.ms = none ∧ out.regs.get r = s.regs.get r := by
  induction n with
  | zero => exact ⟨live, rfl⟩
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    let mid := execute ((List.range n).map copyOneWord).flatten s
    change (execute (copyOneWord n) mid).ms = _ ∧ (execute (copyOneWord n) mid).regs.get r = _
    rw [copy_one_effect mid n ih.1]
    exact ⟨ih.1, by simpa [Regs.get_set_ne, different, Ne.symm different] using ih.2⟩

theorem zeros_register (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64)
    (n : Nat) (r : GPR) (different : r ≠ .rcx) :
    (execute (List.replicate n zeroWord).flatten s).regs.get r = s.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    let mid := execute (List.replicate n zeroWord).flatten s
    have earlier := zero_prefix s live zero n
    change (execute zeroWord mid).regs.get r = _
    rw [zero_word mid earlier.2.2.2.1 earlier.2.2.1]
    simpa [Regs.get_set_ne, different, Ne.symm different] using ih

theorem copy_keep (s : Cpu) (live : s.ms = none) (n : Nat) :
    let t := execute ((List.range n).map copyOneWord).flatten s
    t.regs.get .rsp = s.regs.get .rsp ∧ Carried s t :=
  ⟨(copies_register s live n .rsp (by decide)).2,⟨
    (copies_register s live n .rbx (by decide)).2,
    (copies_register s live n .r13 (by decide)).2,
    (copies_register s live n .r15 (by decide)).2,
    (copies_register s live n .rbp (by decide)).2,
    (copies_register s live n .r12 (by decide)).2,
    (copies_register s live n .r14 (by decide)).2⟩⟩

theorem zero_keep (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64) (n : Nat) :
    let t := execute (List.replicate n zeroWord).flatten s
    t.regs.get .rsp = s.regs.get .rsp ∧ Carried s t :=
  ⟨zeros_register s live zero n .rsp (by decide),⟨
    zeros_register s live zero n .rbx (by decide),
    zeros_register s live zero n .r13 (by decide),
    zeros_register s live zero n .r15 (by decide),
    zeros_register s live zero n .rbp (by decide),
    zeros_register s live zero n .r12 (by decide),
    zeros_register s live zero n .r14 (by decide)⟩⟩

#print axioms xy_word_keep
#print axioms xy_keep
#print axioms copies_register
#print axioms zeros_register
#print axioms copy_keep
#print axioms zero_keep

end Crypto.BlsMillerLoop.X86_64
