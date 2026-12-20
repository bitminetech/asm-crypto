import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcOps
import Proofs.KzgVerifyBlobKzgProof.X86CalcSteps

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

private theorem mul_step (s : Cpu) (d : GPR) (k : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.imulr .q d (.reg .rax) (some k),len⟩ s =
      let t := step ⟨.imulr .q d (.reg .rax) (some k),len⟩ s
      {s with regs := s.regs.set d (s.regs.get .rax * k), rip := s.rip + BitVec.ofNat 64 len, flags := t.flags, oracle := t.oracle} := by
  rw [step_imulr _ _ _ _ live rfl rfl]
  simp only [Cpu.readOperand,Cpu.getReg,Value.trunc_q,Value.writeView_q,imul_low,Bool.false_eq_true,if_false]

theorem add_step (s : Cpu) (d : GPR) (x : Operand) (len : Nat) (live : s.ms = none)
    (ok : (Op.bin .add .q (.reg d) x).lockIllegal = false) :
    step ⟨.bin .add .q (.reg d) x,len⟩ s =
      let a := s.regs.get d
      let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) x
      {s with regs := s.regs.set d (a+b), rip := s.rip + BitVec.ofNat 64 len, flags := Flags.add .q a b s.flags} := by
  have shape : wellFormed2 (.reg d) x = true := rfl
  rw [step]
  simp only [Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,shape,ok,
    Bool.not_true,Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,
    Cpu.setReg,Cpu.setFlags,Cpu.setRip,Flags.addResult,Value.trunc_q,Value.writeView_q]


private theorem scale_step (s : Cpu) (d : GPR) (n : BitVec 8) (live : s.ms = none)
    (nz : Flags.shiftCount .q n ≠ 0) :
    step (shift d n) s =
      let t := step (shift d n) s
      {s with regs := s.regs.set d (s.regs.get d <<< Flags.shiftCount .q n), rip := s.rip + 4#64, flags := t.flags,oracle := t.oracle} := by
  unfold shift
  rw [step_shift_reg_nonzero _ _ _ _ live nz]
  simp [Cpu.getReg,Value.trunc_q,Value.writeView_q]

def index (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 80#64)
def arg0 (eval : Bool) (s : Cpu) :=
  if eval then (index s <<< 5) + s.mem.readSize .q (s.regs.get .rsp + 16#64)
  else (index s <<< 17) + s.regs.get .rbp
def arg1 (eval : Bool) (s : Cpu) :=
  if eval then s.regs.get .r14 else index s * 48#64 + s.regs.get .r12
def arg2 (s : Cpu) := s.regs.get .r14 + 131072#64
def arg3 (eval : Bool) (s : Cpu) :=
  (index s <<< 5) + s.mem.readSize .q (s.regs.get .rsp + if eval then 24#64 else 16#64)
def size (eval : Bool) : Val := if eval then 42 else 48

theorem effect (eval : Bool) (s : Cpu) (live : s.ms = none) :
    let t := execute (ops eval) s
    t.regs.get .rdi = arg0 eval s ∧ t.regs.get .rsi = arg1 eval s ∧
    t.regs.get .rdx = arg2 s ∧ t.regs.get .rcx = arg3 eval s ∧
    t.rip = s.rip + size eval ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.mem = s.mem.writeSize .q (arg2 s) (capacity eval) ∧ t.ms = none := by
  cases eval <;> simp only [execute,ops,plus,move,capacity,Bool.false_eq_true,if_false,if_true,
    List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  case' false =>
    rw [load_word_effect _ _ _ _ _ live,move_q _ .rcx _ _ (by exact live),
      scale_step _ .rcx _ (by exact live) (by decide),add_step _ .rcx _ _ (by exact live) rfl,
      move_q _ .rdi _ _ (by exact live),scale_step _ .rdi _ (by exact live) (by decide),
      add_step _ .rdi _ _ (by exact live) rfl,mul_step _ _ _ _ (by exact live),
      add_step _ .rsi _ _ (by exact live) rfl,lea_word_effect _ _ _ _ _ (by exact live),
      store_imm_q _ .rdx 0 131240 7 (by exact live)]
  case' true =>
    rw [load_word_effect _ _ _ _ _ live,scale_step _ .rax _ (by exact live) (by decide),
      move_q _ .rcx _ _ (by exact live),add_step _ .rcx _ _ (by exact live) rfl,
      move_q _ .rsi _ _ (by exact live),move_q _ .rdi _ _ (by exact live),
      add_step _ .rdi _ _ (by exact live) rfl,lea_word_effect _ _ _ _ _ (by exact live),
      store_imm_q _ .rdx 0 393216 7 (by exact live)]
  all_goals simp (config := {decide := true}) [arg0,arg1,arg2,arg3,index,size,Regs.get_set_ne,
    Cpu.readOperand,Cpu.readMem,Cpu.getReg,Value.trunc_q,Flags.shiftCount,Ea.addr,Ea.offset,
    fromReg,BitVec.add_assoc,live]

#print axioms effect

end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
