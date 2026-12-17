import Proofs.KzgProofImpl.X86Rewind
import Proofs.KzgProofImpl.Headers
import Proofs.KzgBlobToKzgCommitment.X86Arguments

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.ProofImpl.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect store_immediate_effect storeImmediate execute_append)
open Crypto.Kzg.Challenge.X86_64 (lea_q)


def allocate : List Instr := [move .rdi .r14,⟨.lea .q .rsi {base := some .rbx},3⟩,
  ⟨.lea .q .rdx {base := some .r13,disp := 524288},7⟩,⟨.mov .d (.reg .rcx) (.imm 4096),5⟩,
  ⟨.lea .q .r8 {base := some .r13,disp := 655360},7⟩]
def allocated (s : Cpu) :=
  let a := (s.regs.set .rdi (s.regs.get .r14)).set .rsi (s.regs.get .rbx)
  let b := ((a.set .rdx (s.regs.get .r13 + 524288#64)).set .rcx 4096#64).set .r8 (s.regs.get .r13 + 655360#64)
  {s with regs := b, rip := s.rip + 25#64}

theorem allocate_effect (s : Cpu) (live : s.ms = none) : execute allocate s = allocated s := by
  simp only [allocate,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .r14 live,lea_q _ .rsi _ _ _ (by exact live),lea_q _ .rdx _ _ _ (by exact live),
    step_mov_reg_imm _ _ _ (by exact live),lea_q _ .r8 _ _ _ (by exact live)]
  simp (config := {decide := true}) [allocated,Regs.get_set_ne,BitVec.add_assoc,Value.writeView]
  all_goals rfl

theorem linear_split : linearArgs =
    allocate ++ BlobToKzgCommitment.X86_64.headers ++ BlobToKzgCommitment.X86_64.arguments := by decide +kernel

theorem linearArgs_effect (s : Cpu) (live : s.ms = none) :
    let u := execute linearArgs s
    u.regs.get .rdi = s.regs.get .rbx ∧
    u.regs.get .rsi = s.regs.get .r13 + 524288#64 ∧
    u.regs.get .rdx = s.regs.get .r13 + 655360#64 ∧
    u.regs.get .rcx = s.regs.get .r13 + 655368#64 ∧
    u.regs.get .r8 = s.regs.get .r14 ∧
    u.rip = s.rip + 62#64 ∧
    u.mem = (s.mem.writeSize .q (s.regs.get .r13 + 655360#64) 4096#64).writeSize .q (s.regs.get .r13 + 655368#64) 168232#64 ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  rw [linear_split,execute_append,execute_append,allocate_effect _ live]
  have count : (allocated s).regs.get .rcx = 4096#64 := by
    simp (config := {decide := true}) [allocated,Regs.get_set_ne]
  have h := BlobToKzgCommitment.X86_64.header_generic (allocated s) (by simp only [allocated,live]) count
  obtain ⟨regs,mem,pc,ok⟩ := h
  simp only [BlobToKzgCommitment.X86_64.arguments,execute,List.foldl_cons,List.foldl_nil] at regs mem pc ok ⊢
  rw [move_effect _ .r9 .rdi ok,move_effect _ .rdi .rsi (by exact ok),
    move_effect _ .rsi .rdx (by exact ok),move_effect _ .rdx .r8 (by exact ok),
    lea_q _ .rcx .r8 8 4 (by exact ok),move_effect _ .r8 .r9 (by exact ok)]
  simp only [regs,mem,pc,ok]
  simp (config := {decide := true}) [allocated,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ProofImpl.X86_64
