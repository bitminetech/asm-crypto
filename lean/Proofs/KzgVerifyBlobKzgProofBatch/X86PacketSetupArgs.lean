import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketSetupOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

open Crypto.Poly1305.X86_64 (lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_q)

def arg0 (kind : Kind) (s : Cpu) := match kind with
  | .flip => s.regs.get .rbx + 1179936#64
  | .check => s.regs.get .r12
def arg1 (kind : Kind) (s : Cpu) := match kind with
  | .flip => s.regs.get .r12 + 152#64
  | .check => s.regs.get .r14 + 525800#64
def arg2 (kind : Kind) (s : Cpu) := match kind with
  | .flip => s.regs.get .rdx
  | .check => s.regs.get .r15

theorem effect (kind : Kind) (s : Cpu) (live : s.ms = none) :
    let t := execute (ops kind) s
    t.regs.get .rdi = arg0 kind s ∧ t.regs.get .rsi = arg1 kind s ∧
    t.regs.get .rdx = arg2 kind s ∧ t.rip = s.rip + BitVec.ofNat 64 (size kind) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.ms = none := by
  cases kind <;> simp only [execute,ops,Calculate.move,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := first | exact live | decide | rfl) only [move_q,
    lea_word_effect]
  all_goals simp (config := {decide := true}) [arg0,arg1,arg2,size,Regs.get_set_ne,
    BitVec.add_assoc,live]

open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem same_trace (kind : Kind) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (_stack : s.regs.get .rsp = t.regs.get .rsp) :
    eventsFor (ops kind) s = eventsFor (ops kind) t := by
  cases kind <;> simp only [ops,Calculate.move,eventsFor]
  all_goals simp (disch := first | exact ls | exact lt | decide | rfl) only [
    move_q,lea_word_effect]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,leaWord,
    operandAccess,fromReg,pc]

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketSetup
