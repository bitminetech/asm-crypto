import Proofs.KzgVerifyBlobKzgProofBatch.X86PointSetupOps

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
def arg0 (kind : Kind) (s : Cpu) := match kind with
  | .mul => s.regs.get .r14 + 524784#64
  | .delta => s.mem.readSize .q (s.regs.get .rsp) + s.mem.readSize .q (s.regs.get .rsp+80#64) * 144#64
  | .packet => s.regs.get .r14 + 524640#64
def arg1 (kind : Kind) (s : Cpu) := match kind with
  | .mul => s.regs.get .r14 + 524320#64
  | .delta => s.regs.get .r14 + 524928#64
  | .packet => s.regs.get .r14 + 524496#64
def arg2 (kind : Kind) (s : Cpu) := match kind with
  | .mul => s.regs.get .r14 + 524928#64
  | .delta => s.mem.readSize .q (s.regs.get .rsp+48#64) + s.mem.readSize .q (s.regs.get .rsp+80#64) * 144#64
  | .packet => s.regs.get .r12 + 440#64

theorem effect (kind : Kind) (s : Cpu) (live : s.ms = none) :
    let t := execute (ops kind) s
    t.regs.get .rdi = arg0 kind s ∧ t.regs.get .rsi = arg1 kind s ∧
    t.regs.get .rdx = arg2 kind s ∧ t.rip = s.rip + BitVec.ofNat 64 (size kind) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.ms = none := by
  cases kind <;> simp only [execute,ops,plus,List.foldl_cons,List.foldl_nil]
  case' delta =>
    rw [mul_step _ .rax _ _ (by rw [load_word_effect _ _ _ _ _ live];exact live)]
  all_goals simp (disch := first | exact live | decide | rfl) only [load_word_effect,
    lea_word_effect,add_step]
  all_goals simp (config := {decide := true}) [arg0,arg1,arg2,size,Regs.get_set_ne,
    Cpu.readOperand,Cpu.getReg,Value.trunc_q,BitVec.add_assoc,live]

open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem same_trace (kind : Kind) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    eventsFor (ops kind) s = eventsFor (ops kind) t := by
  cases kind <;> simp only [ops,plus,eventsFor]
  case' delta =>
    simp (disch := assumption) only [load_word_effect]
    conv => lhs; rw [mul_step _ .rax _ _ (by exact ls)]
    conv => rhs; rw [mul_step _ .rax _ _ (by exact lt)]
  all_goals simp (disch := first | exact ls | exact lt | decide | rfl) only [
    load_word_effect,lea_word_effect,add_step]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,loadWord,leaWord,
    operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,pc,stack]

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointSetup
