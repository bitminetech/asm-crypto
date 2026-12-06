import Proofs.BlsSecretKey.X86Decision
import Proofs.BlsSecretKey.X86Return

namespace Crypto.BlsSecretKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (writeLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.X86_64 (byteView byteView_read64)

def path (accepted : Bool) : List Instr := prefixCode ++ if accepted then success else failure

def HoldsReturn (s : Cpu) : Prop :=
  ∀ j : Fin 8, ¬(s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rsi).toNat < 32

private theorem store_keeps_link (s : Cpu) (borrowed : HoldsReturn s) :
    (storedKey s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  simp only [byteView_read64, stored_memory]
  exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (Nat.le_of_not_gt (borrowed j)))

structure SerialResult (s out : Cpu) (accepted : Bool) : Prop where
  branchTarget : (execute prefixCode s).rip = s.rip + (if accepted then 0x54#64 else 0x69#64)
  status : out.regs.get .rax = if accepted then 0#64 else 4#64
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  memory : byteView out.mem = if accepted then
    writeLimbs (byteView s.mem) (s.regs.get .rsi) (digestWords (byteView s.mem) (s.regs.get .rdi))
    else byteView s.mem
  registers : ∀ r ∉ ([.rax, .rcx, .rdx, .rsp, .r8, .r9, .r10] : List GPR), out.regs.get r = s.regs.get r
  live : out.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4200000 in
theorem serial (s : Cpu) (live : s.ms = none) (linked : poolWords s s.rip = modulusWords)
    (target : canonical (s.rip + 0x69#64) = true)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) (borrowed : HoldsReturn s)
    (accepted : Bool) (valid : accepted = true ↔ validKey s) :
    SerialResult s (execute (path accepted) s) accepted := by
  have facts := decision s live linked target
  rw [path, execute_append]
  generalize result : execute prefixCode s = ready at facts ⊢
  have sp := facts.kept .rsp (by simp)
  have dst := facts.kept .rsi (by simp)
  have link : ready.mem.readSize .q (ready.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [facts.memory, sp]
  have branch : (execute prefixCode s).rip = s.rip + (if accepted then 0x54#64 else 0x69#64) := by
    rw [result, facts.position]
    cases accepted
    · have no : ¬validKey s := by simpa using valid.mpr
      simp [no]
    · simp [valid.mp rfl]
  have preserve (r : GPR) (outside : r ∉ ([.rax, .rcx, .rdx, .rsp, .r8, .r9, .r10] : List GPR)) :
      r ≠ .rax ∧ r ≠ .rsp ∧ ready.regs.get r = s.regs.get r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    obtain ⟨a, c, d, stack, r8, r9, r10⟩ := outside
    refine ⟨a, stack, facts.kept r ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, c, d, r8, r9, r10⟩
  cases accepted
  · change SerialResult s (execute failure ready) false
    have native := return_invalid ready facts.live (by rwa [link])
    rw [native]
    refine ⟨branch, ?_, link, ?_, ?_, ?_, facts.live⟩
    · simp [finish, Regs.get_set_ne, Regs.get_set_same]
    · simp [finish, Regs.get_set_same, sp]
    · simp [finish, facts.memory]
    · intro r outside
      obtain ⟨a, stack, saved⟩ := preserve r outside
      simp [finish, Regs.get_set_ne, a.symm, stack.symm, saved]
  · change SerialResult s (execute success ready) true
    have holds : HoldsReturn ready := by simpa only [HoldsReturn, sp, dst] using borrowed
    have sameLink := (store_keeps_link ready holds).trans link
    have native := return_valid ready facts.live (by rwa [sameLink])
    rw [native]
    refine ⟨branch, ?_, sameLink, ?_, ?_, ?_, facts.live⟩
    · simp [finish, Regs.get_set_ne, Regs.get_set_same]
    · simp [finish, storedKey, Regs.get_set_same, sp]
    · change byteView (storedKey ready).mem = _
      rw [stored_memory, facts.memory, dst, facts.words, if_pos rfl]
    · intro r outside
      obtain ⟨a, stack, saved⟩ := preserve r outside
      simp [finish, storedKey, Regs.get_set_ne, a.symm, stack.symm, saved]

end Crypto.BlsSecretKey.X86_64
