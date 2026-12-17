import Proofs.KzgFrMul.X86SignedLow
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Capacity

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.FrMul.X86_64 (imul_low)

def hashWork (s : Cpu) :=
  s.regs.get .r15 + (s.mem.readSize .q (s.regs.get .rsp)) * 8#64 + 2288#64

def hashSize (s : Cpu) :=
  CellChallenge.scratchWord (s.mem.readSize .q (s.regs.get .rsp)) (s.regs.get .rax)

structure HashSetup (s u : Cpu) : Prop where
  live : u.ms = none
  pc : u.rip = s.rip + 38#64
  memory : u.mem = s.mem.writeSize .q (hashWork s) (hashSize s)
  requestPtr : u.regs.get .rdi = s.regs.get .r15
  workPtr : u.regs.get .rsi = hashWork s
  resultPtr : u.regs.get .rdx = s.regs.get .r15 + 64#64
  saved : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rsi → r ≠ .rdi → r ≠ .rdx →
    u.regs.get r = s.regs.get r

theorem hashArgs_effect (s : Cpu) (live : s.ms = none) : HashSetup s (execute hashArgs s) := by
  simp only [hashArgs_bytes,hashArgsOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea _ _ _ live rfl,step_mov_reg_mem _ _ _ (by exact live) rfl,
    step_imulr .q .rcx (.reg .rax) (some 2112#64) (by exact live) (by decide) rfl]
  dsimp only
  rw [step_imulr .q .rax (.reg .rsi) (some 48#64) (by exact live) (by decide) rfl]
  dsimp only
  rw [step_lea _ .rsi _ (by exact live) rfl,step_lea _ .rdx _ (by exact live) rfl,
    step_lea _ .rax _ (by exact live) rfl,step_mov_mem_reg _ _ _ (by exact live) rfl]
  constructor <;> simp (config := {decide := true}) [Cpu.readOperand,Cpu.getReg,Value.trunc_q,Value.writeView_q,fromReg,Ea.addr,Ea.offset,
    Scale.toVal,Regs.get_set_same,Regs.get_set_ne,imul_low,BitVec.add_assoc,live,hashWork,
    hashSize,CellChallenge.scratchWord]
  all_goals intro r a b c d e; simp [Regs.get_set_ne,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]

#print axioms hashArgs_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
