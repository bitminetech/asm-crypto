import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeSetup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Arrays (Keep)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)
open Crypto.Kzg.CellChallenge.X86_64 (store_effect)
open Crypto.Kzg.FrMul.X86_64 (imul_low)

def extent (s : Cpu) :=
  CellChallenge.scratchWord (s.mem.readSize .q (s.regs.get .rdi))
    (s.mem.readSize .q (s.regs.get .rdi + 16#64))

theorem size_effect (s : Cpu) (live : s.ms = none) :
    let t := execute size s
    Keep s t ∧ t.mem = s.mem.writeSize .q (s.regs.get .rsi) (extent s) ∧
    t.rip = s.rip + 20#64 ∧
    t.regs.get .rdi = s.regs.get .rdi ∧ t.regs.get .rsi = s.regs.get .rsi ∧ t.regs.get .rdx = s.regs.get .rdx := by
  simp only [execute,size,multiply,keys,rows,List.foldl_cons,List.foldl_nil]
  rw [step_imulr _ _ _ _ live rfl rfl,step_imulr _ _ _ _ (by exact live) rfl rfl,
    step_lea _ _ _ (by exact live) rfl,store_effect _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [Keep,extent,CellChallenge.scratchWord,Cpu.readOperand,
    Cpu.readMem,fromReg,Ea.addr,Ea.offset,X86.Scale.toVal,Value.trunc_q,Value.writeView_q,
    imul_low,Regs.get_set_ne,BitVec.add_assoc]

#print axioms size_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
