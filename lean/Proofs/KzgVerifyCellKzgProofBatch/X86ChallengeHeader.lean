import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeSize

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

def memory (s : Cpu) :=
  let m1 := s.mem.writeSize .q (s.regs.get .r15 + 274472#64) (s.mem.readSize .q (s.regs.get .rsp + 88#64))
  let m2 := m1.writeSize .q (s.regs.get .r15 + 274480#64) (m1.readSize .q (s.regs.get .rsp))
  let m3 := m2.writeSize .q (s.regs.get .r15 + 274488#64) (m2.readSize .q (s.regs.get .rsp + 112#64))
  let m4 := m3.writeSize .q (s.regs.get .r15 + 274496#64) (m3.readSize .q (s.regs.get .rsp + 8#64))
  let m5 := m4.writeSize .q (s.regs.get .r15 + 274504#64) (s.regs.get .r12)
  let m6 := m5.writeSize .q (s.regs.get .r15 + 274512#64) (s.regs.get .r13)
  let m7 := m6.writeSize .q (s.regs.get .r15 + 274520#64) (s.regs.get .r14)
  m7

theorem header_effect (s : Cpu) (live : s.ms = none) :
    let t := execute header s
    Keep s t ∧ t.mem = memory s ∧ t.rip = s.rip + 68#64 := by
  simp (config := {decide := true}) [Keep,header,memory,store_effect,load_word_effect,
    live,execute,Regs.get_set_ne,BitVec.add_assoc]

#print axioms header_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
