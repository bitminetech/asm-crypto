import Proofs.KzgVerifyBlobKzgProofBatch.X86DecodeRegisters

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)


open Crypto.Kzg.Challenge.X86_64 (move_q store_imm_q)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)

theorem preserves (eval : Bool) (p : Placement) (base : BitVec 64) (s : Cpu) (live : s.ms = none) :
    Preserves s (launch eval p base s) := by
  cases eval <;> simp only [launch,execute,ops,shift,plus,move,capacity,Bool.false_eq_true,if_false,if_true,
    List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  case' false =>
    rw [load_word_effect _ _ _ _ _ live,move_q _ .rcx _ _ (by exact live),
      step_shift_reg_nonzero _ _ .rcx _ (by exact live) (by decide),add_step _ .rcx _ _ (by exact live) rfl,
      move_q _ .rdi _ _ (by exact live),step_shift_reg_nonzero _ _ .rdi _ (by exact live) (by decide),
      add_step _ .rdi _ _ (by exact live) rfl,step_imulr .q .rsi _ _ (by exact live) rfl rfl,
      add_step _ .rsi _ _ (by exact live) rfl,lea_word_effect _ _ _ _ _ (by exact live),
      store_imm_q _ .rdx 0 131240 7 (by exact live)]
  case' true =>
    rw [load_word_effect _ _ _ _ _ live,step_shift_reg_nonzero _ _ .rax _ (by exact live) (by decide),
      move_q _ .rcx _ _ (by exact live),add_step _ .rcx _ _ (by exact live) rfl,
      move_q _ .rsi _ _ (by exact live),move_q _ .rdi _ _ (by exact live),
      add_step _ .rdi _ _ (by exact live) rfl,lea_word_effect _ _ _ _ _ (by exact live),
      store_imm_q _ .rdx 0 393216 7 (by exact live)]
  all_goals constructor <;> rfl

#print axioms preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
