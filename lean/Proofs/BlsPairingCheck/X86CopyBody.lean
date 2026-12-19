import Proofs.BlsPairingCheck.X86CopyStart

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)

omit [FeatureProfile] in
theorem word_body (s : Cpu) (live : s.ms = none) :
    let t := execute copyBody s
    t.mem = s.mem.writeSize .q (s.regs.get .rbp + s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rbp + s.regs.get .rax + 576#64)) ∧
    t.rip = s.rip + 23#64 ∧ t.ms = none ∧
    t.regs.get .rax = s.regs.get .rax + 8#64 ∧
    (∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r) ∧
    t.flags.zf = decide (s.regs.get .rax + 8#64 = 576#64) := by
  simp only [copyBody, execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rcx _ live rfl,step_mov_mem_reg .q _ .rcx (by exact live) rfl,
    step_lea .q .rax _ (by exact live) rfl,step_cmp_reg_imm _ _ _ (by exact live)]
  have eq (v : Word) : v - 576#64 = 0#64 ↔ v = 576#64 := by
    constructor
    · intro h
      have add := congrArg (fun x : Word => x + 576#64) h
      simpa only [BitVec.sub_add_cancel,BitVec.zero_add] using add
    · intro h
      simp [h]
  simp (config := {decide := true}) [Cpu.getReg,Ea.addr,Ea.offset,fromReg,
    Value.writeView_q,Regs.get_set_ne,live,BitVec.add_assoc,Flags.sub,Flags.fromResult,
    Value.isZero,Flags.subResult,Scale.toVal,Value.trunc_q]
  constructor
  · intro r h k
    simp [Regs.get_set_ne,Ne.symm h,Ne.symm k]
  · apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,eq]

omit [FeatureProfile] in
theorem word_observations (pc : s.rip = t.rip) (live : s.ms = none) (ok : t.ms = none)
    (idx : s.regs.get .rax = t.regs.get .rax) (ptr : s.regs.get .rbp = t.regs.get .rbp) :
    copyEvents s = copyEvents t := by
  simp only [copyEvents,wordCode,copyBody,List.cons_append,List.nil_append,observations]
  rw [step_mov_reg_mem .q .rcx _ live rfl,step_mov_mem_reg .q _ .rcx (by exact live) rfl,
    step_lea .q .rax _ (by exact live) rfl,step_cmp_reg_imm _ _ _ (by exact live)]
  rw [step_mov_reg_mem .q .rcx _ ok rfl,step_mov_mem_reg .q _ .rcx (by exact ok) rfl,
    step_lea .q .rax _ (by exact ok) rfl,step_cmp_reg_imm _ _ _ (by exact ok)]
  simp (config := {decide := true}) [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Ea.addr,Ea.offset,Scale.toVal,Regs.get_set_ne,idx,ptr,pc]

omit [FeatureProfile] in
theorem word_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ j < 8, let p := s.regs.get .rbp + s.regs.get .rax + 576#64 + BitVec.ofNat 64 j
                     canonical p = true ∧ a.readable p)
    (write : ∀ j < 8, let p := s.regs.get .rbp + s.regs.get .rax + BitVec.ofNat 64 j
                      canonical p = true ∧ a.writable p) :
    Crypto.BlsFp12CyclotomicPow.X86_64.Grants a wordCode s := by
  simp only [wordCode,copyBody,List.cons_append,List.nil_append]
  refine ⟨⟨[⟨false, s.regs.get .rbp + s.regs.get .rax + 576#64, 8⟩], ?_, ?_⟩,
    ⟨[⟨true, s.regs.get .rbp + s.regs.get .rax, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal]
  · intro e h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨j,hj,rfl⟩ := hp
    exact read j hj
  · rw [step_mov_reg_mem .q .rcx _ live rfl]
    simp (config := {decide := true}) [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get_set_ne]
  · intro e h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨j,hj,rfl⟩ := hp
    exact write j hj

#print axioms word_body
#print axioms word_observations
#print axioms word_grants

end Crypto.BlsPairingCheck.X86_64
