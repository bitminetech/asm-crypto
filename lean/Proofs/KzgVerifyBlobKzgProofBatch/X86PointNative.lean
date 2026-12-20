import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaPointStage

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

open Calculate (add_step)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)

open private mul_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
theorem saved (kind : Kind) (p : Placement) (base : BitVec 64) (s : Cpu) (live : s.ms = none) :
    (launch kind p base s).regs.get .rbx = s.regs.get .rbx ∧
    (launch kind p base s).regs.get .rbp = s.regs.get .rbp ∧
    (launch kind p base s).regs.get .r12 = s.regs.get .r12 ∧
    (launch kind p base s).regs.get .r14 = s.regs.get .r14 ∧
    (launch kind p base s).regs.get .r15 = s.regs.get .r15 ∧
    (launch kind p base s).regs.get .r13 = s.regs.get .r13 := by
  cases kind <;> simp only [launch,Calls.entered,execute,ops,plus,List.foldl_cons,List.foldl_nil]
  case' delta =>
    rw [mul_step _ .rax _ _ (by rw [load_word_effect _ _ _ _ _ live];exact live)]
  all_goals simp (disch := first | exact live | decide | rfl) only [load_word_effect,
    lea_word_effect,add_step]
  all_goals simp (config := {decide := true}) [Regs.get_set_ne]

#print axioms saved
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointSetup
