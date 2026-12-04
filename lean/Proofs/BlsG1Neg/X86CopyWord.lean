import Proofs.BlsG1Neg.X86Code

namespace Crypto.BlsG1Neg.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord saveWord)

theorem read_word (s : Cpu) (live : s.ms = none) :
    step (loadWord .rax .rcx 0 3) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rcx)), rip := s.rip + 3#64} := by
  unfold loadWord
  rw [step_mov_reg_mem _ _ _ live rfl]
  simp [fromReg, Ea.addr, Ea.offset, Value.writeView_q]

theorem store_word (s : Cpu) (live : s.ms = none) :
    step (saveWord .rdx 0 .rax 3) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .rax), rip := s.rip + 3#64} := by
  unfold saveWord
  rw [step_mov_mem_reg _ _ _ live rfl]
  simp [fromReg, Ea.addr, Ea.offset, Cpu.getReg, Value.trunc_q]

theorem address_effect (s : Cpu) (dst src : GPR) (disp : Val) (width : Nat) (live : s.ms = none) :
    step (address dst src disp width) s = {s with
      regs := s.regs.set dst (s.regs.get src + disp), rip := s.rip + BitVec.ofNat 64 width} := by
  unfold address
  rw [step_lea _ _ _ live rfl]
  simp [fromReg, Ea.offset, Value.writeView_q]

def copyWordState (s : Cpu) : Cpu :=
  let source := s.regs.get .rcx
  let target := s.regs.get .rdx
  let value := s.mem.readSize .q source
  {s with
    regs := ((s.regs.set .rax value).set .rcx (source + 8#64)).set .rdx (target + 8#64)
    mem := s.mem.writeSize .q target value
    rip := s.rip + 14#64}

set_option maxRecDepth 8192 in
theorem copy_word_effect (s : Cpu) (live : s.ms = none) : execute copyWord s = copyWordState s := by
  simp only [copyWord, execute, List.foldl_cons, List.foldl_nil]
  rw [read_word s live, store_word _ (by exact live),
    address_effect _ .rcx .rcx 8 4 (by exact live),
    address_effect _ .rdx .rdx 8 4 (by exact live)]
  simp (config := {decide := true}) [copyWordState, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

theorem copy_word_public (s : Cpu) :
    let out := copyWordState s
    out.regs.get .rcx = s.regs.get .rcx + 8#64 ∧
    out.regs.get .rdx = s.regs.get .rdx + 8#64 ∧ out.rip = s.rip + 14#64 ∧
    out.ms = s.ms ∧ (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → out.regs.get r = s.regs.get r) := by
  simp (config := {decide := true}) [copyWordState, Regs.get_set_ne, Regs.get_set_same]
  intro r ra rc rd
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm rd), Regs.get_set_ne _ _ _ _ (Ne.symm rc),
    Regs.get_set_ne _ _ _ _ (Ne.symm ra)]

end Crypto.BlsG1Neg.X86_64
