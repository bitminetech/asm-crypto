import Proofs.KzgVerifyCellKzgProofBatch.X86RowOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.Poly1305.X86_64 (load_word_effect)

def input (s : Cpu) : Rows → BitVec 64
  | .commitments => s.regs.get .rax * 48#64 + s.regs.get .rbp
  | .cells => s.regs.get .r13 + (s.regs.get .rax <<< 11)
  | .proofs => s.regs.get .rax * 48#64 + s.regs.get .r14

def output (s : Cpu) : Rows → BitVec 64
  | .commitments => s.mem.readSize .q (s.regs.get .rsp + 88#64) * 144#64 + s.mem.readSize .q (s.regs.get .rsp + 16#64)
  | .cells => s.mem.readSize .q (s.regs.get .rsp + 32#64) + (s.regs.get .rax <<< 11)
  | .proofs => s.regs.get .rax * 144#64 + s.mem.readSize .q (s.regs.get .rsp + 24#64)

def argumentSize : Rows → BitVec 64
  | .commitments => 21
  | .cells => 24
  | .proofs => 19

theorem arguments (r : Rows) (s : Cpu) (live : s.ms = none) :
    let t := execute (args r) s
    t.regs.get .rdi = input s r ∧
    t.regs.get .rsi = (if r = .cells then s.rip + 3302#64 else output s r) ∧
    (r = .cells → t.regs.get .rdx = output s r) ∧
    t.rip = s.rip + argumentSize r ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.ms = none := by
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
  all_goals simp (config := {decide := true}) [input,output,argumentSize,live,Cpu.readOperand,
    Cpu.getReg,Cpu.readMem,Value.trunc_q,Value.writeView_q,imul_low,Flags.shiftCount,fromReg,
    Regs.get_set_ne,Ea.addr,Ea.offset,Scale.toVal,BitVec.add_assoc]

#print axioms arguments
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
