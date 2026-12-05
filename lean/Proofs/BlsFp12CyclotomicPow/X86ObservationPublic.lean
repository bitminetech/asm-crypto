import Proofs.BlsFp12CyclotomicPow.X86Segment
import Proofs.BlsFp12CyclotomicPow.X86Code
import Proofs.BlsFp12Conjugate.X86CopyStep
import Proofs.AES128CTR.X86FrameTrace
import Proofs.AES128CTR.X86PublicFragment

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.X86_64 (Event ScalarLeaf)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (ctrAccesses ctr_scalar_accesses PublicRegisters checkPublicFragment public_fragment)
open Crypto.BlsFp2Add.X86_64 (lea_reg)

private theorem scalar_observed (s : Cpu) (i : Instr) (scalar : ScalarLeaf i) :
    observed s i = ctrAccesses s i := by
  rw [ctr_scalar_accesses scalar]
  obtain ⟨op, len⟩ := i
  obtain ⟨shape, eq⟩ := scalar
  change op = shape.op at eq
  subst op
  cases shape <;> rfl

theorem scalar_bridge (ops : List Instr) (s : Cpu) (scalar : ∀ i ∈ ops, ScalarLeaf i) :
    observations ops s = Crypto.AES128CTR.X86_64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, Crypto.AES128CTR.X86_64.observations, scalar_observed s i (scalar i (by simp)),
      ih _ (fun j m => scalar j (by simp [m]))]

theorem scalar_public (ops : List Instr) (known : List GPR) {s t : Cpu}
    (scalar : ∀ i ∈ ops, ScalarLeaf i) (check : checkPublicFragment known ops = true)
    (same : PublicRegisters known s t) (left : (execute ops s).ms = none)
    (right : (execute ops t).ms = none) : observations ops s = observations ops t := by
  rw [scalar_bridge ops s scalar, scalar_bridge ops t scalar]
  exact (public_fragment same check left right).1

private theorem copy_word_events (s : Cpu) (live : s.ms = none) :
    observations copyWord s = [
      (s.rip, copyWord[0], [⟨false, s.regs.get .rcx, 8⟩]),
      (s.rip + 3#64, copyWord[1], [⟨true, s.regs.get .rdx, 8⟩]),
      (s.rip + 6#64, copyWord[2], []),
      (s.rip + 10#64, copyWord[3], [])] := by
  simp only [copyWord, observations, Crypto.Poly1305.X86_64.loadWord, Crypto.Poly1305.X86_64.saveWord]
  rw [step_mov_reg_mem .q .rax _ live rfl, step_mov_mem_reg .q _ .rax (by exact live) rfl,
    show step ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩ _ = _ from lea_reg _ .rcx .rcx 8 4 (by exact live)]
  simp (config := {decide := true}) [observed, Crypto.Poly1305.X86_64.loadWord,
    Crypto.Poly1305.X86_64.saveWord, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg,
    Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_assoc]

theorem copy_public (n : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx)
    (dst : s.regs.get .rdx = t.regs.get .rdx) (left : s.ms = none) (right : t.ms = none) :
    observations (List.replicate n copyWord).flatten s =
      observations (List.replicate n copyWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, observations_append, copy_word_events _ left,
      copy_word_events _ right, pc, src, dst]
    have a := Crypto.BlsFp12Conjugate.X86_64.copy_word s left
    have b := Crypto.BlsFp12Conjugate.X86_64.copy_word t right
    exact congrArg (_ ++ ·) (ih (a.2.2.2.1.trans (congrArg (· + 14#64) pc) |>.trans b.2.2.2.1.symm)
      (a.2.1.trans (congrArg (· + 8#64) src) |>.trans b.2.1.symm)
      (a.2.2.1.trans (congrArg (· + 8#64) dst) |>.trans b.2.2.1.symm)
      a.2.2.2.2.1 b.2.2.2.2.1)

end Crypto.BlsFp12CyclotomicPow.X86_64
