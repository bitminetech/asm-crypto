import Proofs.KzgVerifyCellKzgProofBatch.X86RowLaunch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.Poly1305.X86_64 (load_word_effect)

theorem preserved (r : Rows) (s : Cpu) (live : s.ms = none) :
    Arrays.Keep s (execute (args r) s) := by
  cases r <;> simp only [args,execute,List.foldl_cons,List.foldl_nil]
  case' commitments =>
    rw [step_imulr _ _ _ _ live rfl rfl,add_step _ .rdi _ _ (by exact live) rfl,
      step_imulr _ _ _ _ (by exact live) rfl rfl,add_step _ _ _ _ (by exact live) rfl]
  case' cells =>
    rw [step_shift_reg_nonzero _ _ _ _ live (by decide),load_word_effect _ _ _ _ _ (by exact live),
      add_step _ _ _ _ (by exact live) rfl,step_lea _ .rdi _ (by exact live) rfl,
      step_lea _ _ _ (by exact live) rfl]
  case' proofs =>
    rw [step_imulr _ _ _ _ live rfl rfl,add_step _ .rdi _ _ (by exact live) rfl,
      step_imulr _ _ _ _ (by exact live) rfl rfl,add_step _ _ _ _ (by exact live) rfl]
  all_goals simp (config := {decide := true}) [Arrays.Keep,live,Cpu.readOperand,
    Cpu.getReg,Cpu.readMem,Value.trunc_q,Value.writeView_q,imul_low,Flags.shiftCount,fromReg,
    Regs.get_set_ne,Ea.addr,Ea.offset,Scale.toVal,BitVec.add_assoc]

open Crypto.Kzg.BatchImages.CellRoutine.X86_64

theorem entered_saved (s : Cpu) (r : Rows) (base : Val) (i : Fin 6) :
    (Calls.entered (call r) base s).regs.get (Crypto.X86_64.savedReg i) =
      s.regs.get (Crypto.X86_64.savedReg i) := by
  have ne : Crypto.X86_64.savedReg i ≠ .rsp := by revert i; decide +kernel
  simp [Calls.entered,Regs.get_set_ne,Ne.symm ne]

#print axioms preserved
#print axioms entered_saved
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
