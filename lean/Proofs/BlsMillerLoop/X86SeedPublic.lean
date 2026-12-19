import Proofs.BlsMillerLoop.X86SeedTrace
import Proofs.AES128CTR.X86PublicFragment

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord saveWord execute_append)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copy_prefix copy_word)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations observed Grants copyOneWord copy_one_effect
  zeroWord zero_word)
open Crypto.AES128CTR.X86_64 (PublicRegisters)

theorem seed_append (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, observations, execute, List.foldl_cons, ih]

theorem word_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ i < 8, canonical (src s + BitVec.ofNat 64 i) = true ∧ a.readable (src s + BitVec.ofNat 64 i))
    (write : ∀ i < 8, canonical (dst s + BitVec.ofNat 64 i) = true ∧ a.writable (dst s + BitVec.ofNat 64 i)) :
    Grants a copyWord s := by
  simp only [copyWord, Grants, loadWord, saveWord]
  refine ⟨⟨[⟨false, src s, 8⟩], ?_, ?_⟩, ⟨⟨[⟨true, dst s, 8⟩], ?_, ?_⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩
  · simp [observed, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, src]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact read _ within
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [observed, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, dst, Regs.get_set_ne]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact write _ within


theorem xy_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (allowed : CopyAccess (CanRead a) (CanWrite a) (dst s) (src s) 36)
    (n : Nat) (fits : n ≤ 36) :
    Grants a (List.replicate n copyWord).flatten s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have effect := copy_prefix s live allowed.dest allowed.source (.inr allowed.apart) n (by omega)
    simp only [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    apply (joined a _ _ s).mpr
    refine ⟨ih (by omega),word_grants _ a effect.live ?_ ?_⟩
    · intro i within
      rw [show src (execute (List.replicate n copyWord).flatten s) = _ from effect.source,
        BitVec.add_assoc,← BitVec.ofNat_add]
      exact allowed.reads _ (caller_region_contains_offset _ allowed.source _ (by change _ < 8 * 36;omega))
    · intro i within
      rw [show dst (execute (List.replicate n copyWord).flatten s) = _ from effect.target,
        BitVec.add_assoc,← BitVec.ofNat_add]
      exact allowed.writes _ (caller_region_contains_offset _ allowed.dest _ (by change _ < 8 * 36;omega))

theorem xy_public (n : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (source : s.regs.get .rcx = t.regs.get .rcx) (target : s.regs.get .rdx = t.regs.get .rdx)
    (ls : s.ms = none) (lt : t.ms = none) :
    observations (List.replicate n copyWord).flatten s =
      observations (List.replicate n copyWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have head : observations copyWord s = observations copyWord t := by
      simp only [copyWord,loadWord,saveWord,observations]
      rw [step_mov_reg_mem .q .rax _ ls rfl,step_mov_reg_mem .q .rax _ lt rfl,
        step_mov_mem_reg .q _ .rax (by exact ls) rfl,step_mov_mem_reg .q _ .rax (by exact lt) rfl,
        BlsFp2Neg.X86_64.lea_reg _ .rcx .rcx 8 4 (by exact ls),
        BlsFp2Neg.X86_64.lea_reg _ .rcx .rcx 8 4 (by exact lt)]
      simp (config := {decide := true}) [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,pc,source,target]
    obtain ⟨_,sa,da,pa,la,_⟩ := copy_word s ls
    obtain ⟨_,sb,db,pb,lb,_⟩ := copy_word t lt
    have next := ih (pa.trans ((congrArg (· + 14#64) pc).trans pb.symm))
      (sa.trans ((congrArg (· + 8#64) source).trans sb.symm))
      (da.trans ((congrArg (· + 8#64) target).trans db.symm)) la lb
    simp only [List.replicate_succ,List.flatten_cons,seed_append,head]
    exact congrArg _ next

theorem one_words_public (indices : List Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx)
    (dst : s.regs.get .rdx = t.regs.get .rdx) (base : s.regs.get .rbx = t.regs.get .rbx)
    (left : s.ms = none) (right : t.ms = none) :
    observations (indices.map copyOneWord).flatten s =
      observations (indices.map copyOneWord).flatten t ∧
    PublicRegisters [.rcx, .rdx, .rbx] (execute (indices.map copyOneWord).flatten s)
      (execute (indices.map copyOneWord).flatten t) := by
  induction indices generalizing s t with
  | nil =>
    refine ⟨rfl, ⟨pc, ?_⟩⟩
    intro r h
    simp at h
    rcases h with rfl | rfl | rfl
    · exact src
    · exact dst
    · exact base
  | cons n rest ih =>
    have pair : observations (copyOneWord n) s = observations (copyOneWord n) t := by
      simp only [copyOneWord, loadWord, saveWord, observations]
      rw [step_mov_reg_mem .q .rax _ left rfl, step_mov_reg_mem .q .rax _ right rfl]
      simp (config := {decide := true}) [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        fromReg, Ea.addr, Ea.offset, Regs.get_set_ne, pc, src, dst]
    simp only [List.map_cons, List.flatten_cons, seed_append, execute_append]
    have u := copy_one_effect s n left
    have v := copy_one_effect t n right
    obtain ⟨trace, final⟩ := ih (s := execute (copyOneWord n) s) (t := execute (copyOneWord n) t)
      (by rw [u, v, pc]) (by rw [u, v]; simpa (config := {decide := true}) [Regs.get_set_ne] using src)
      (by rw [u, v]; simpa (config := {decide := true}) [Regs.get_set_ne] using dst)
      (by rw [u, v]; simpa (config := {decide := true}) [Regs.get_set_ne] using base)
      (by rw [u]; exact left) (by rw [v]; exact right)
    exact ⟨congrArg₂ List.append pair trace, final⟩

theorem zeros_public (n : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (dst : s.regs.get .rcx = t.regs.get .rcx)
    (left : s.ms = none) (right : t.ms = none) (za : s.regs.get .rax = 0#64) (zb : t.regs.get .rax = 0#64) :
    observations (List.replicate n zeroWord).flatten s =
      observations (List.replicate n zeroWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have head : observations zeroWord s = observations zeroWord t := by
      simp only [zeroWord, saveWord, observations]
      rw [step_mov_mem_reg .q _ .rax left rfl, step_mov_mem_reg .q _ .rax right rfl]
      simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, pc, dst]
    have a := zero_word s left za
    have b := zero_word t right zb
    have body := ih (s := execute zeroWord s) (t := execute zeroWord t)
      (by rw [a, b, pc]) (by rw [a, b]; simpa using congrArg (· + 8#64) dst)
      (by rw [a]; exact left) (by rw [b]; exact right)
      (by rw [a]; simpa (config := {decide := true}) [Regs.get_set_ne] using za)
      (by rw [b]; simpa (config := {decide := true}) [Regs.get_set_ne] using zb)
    simpa only [List.replicate_succ, List.flatten_cons, seed_append] using congrArg₂ List.append head body

#print axioms seed_append
#print axioms word_grants
#print axioms xy_grants
#print axioms xy_public
#print axioms one_words_public
#print axioms zeros_public

end Crypto.BlsMillerLoop.X86_64
