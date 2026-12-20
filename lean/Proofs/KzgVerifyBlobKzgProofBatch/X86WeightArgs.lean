import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

open Calculate (add_step shift)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)

def arg2 (products : Bool) (s : Cpu) :=
  s.mem.readSize .q (s.regs.get .rsp + if products then 40#64 else 32#64) + (s.regs.get .rax <<< 5)
def arg0 (products : Bool) (s : Cpu) :=
  if products then s.mem.readSize .q (s.regs.get .rsp+16#64) + (s.regs.get .rax <<< 5)
  else arg2 false s + (-32#64)
def arg1 (products : Bool) (s : Cpu) :=
  if products then s.mem.readSize .q (s.regs.get .rsp+32#64) + (s.regs.get .rax <<< 5)
  else s.regs.get .r14 + 524288#64

theorem effect (products : Bool) (s : Cpu) (live : s.ms = none) :
    let t := execute (ops products) s
    t.regs.get .rdi = arg0 products s ∧ t.regs.get .rsi = arg1 products s ∧
    t.regs.get .rdx = arg2 products s ∧ t.rip = s.rip + BitVec.ofNat 64 (size products) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.ms = none := by
  cases products <;> simp only [execute,ops,plus,List.cons_append,List.nil_append,List.foldl_cons,
    List.foldl_nil,Bool.false_eq_true,if_false,if_true]
  all_goals rw [scale_step _ .rax _ live (by decide)]
  all_goals simp (disch := first | exact live | decide | rfl) only [load_word_effect,
    lea_word_effect,add_step]
  all_goals simp (config := {decide := true}) [arg0,arg1,arg2,size,Regs.get_set_ne,
    Cpu.readOperand,Cpu.getReg,Value.trunc_q,Flags.shiftCount,BitVec.add_assoc,live]

open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem same_trace (products : Bool) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    eventsFor (ops products) s = eventsFor (ops products) t := by
  cases products <;> simp only [ops,plus,List.cons_append,List.nil_append,
    Bool.false_eq_true,if_false,if_true,eventsFor]
  all_goals simp (disch := first | exact ls | exact lt | decide | rfl) only [
    shift,step_shift_reg_nonzero,load_word_effect,lea_word_effect,add_step]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,loadWord,leaWord,
    operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,pc,stack]

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightArgs
