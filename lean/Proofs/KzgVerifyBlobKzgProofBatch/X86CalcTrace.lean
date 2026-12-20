import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcOps
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 2200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)


open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)
open Crypto.ARM64.Imported (DataAccess)

def data (eval : Bool) (s : Cpu) : List (List DataAccess) :=
  let sp := s.regs.get .rsp
  let endStore := [⟨true,arg2 s,8⟩]
  if eval then [[rd (sp+80)],[],[],[rd (sp+24)],[],[],[rd (sp+16)],[],endStore]
  else [[rd (sp+80)],[],[],[rd (sp+16)],[],[],[],[],[],[],endStore]

def log (eval : Bool) (s : Cpu) := record s.rip (ops eval) (data eval s)
theorem events (eval : Bool) (s : Cpu) (live : s.ms = none) :
    eventsFor (ops eval) s = log eval s := by
  cases eval <;> simp only [log,record,data,ops,plus,move,capacity,Bool.false_eq_true,if_false,if_true,
    List.cons_append,List.nil_append,eventsFor]
  all_goals simp (disch := first | exact live | decide) only [
    load_word_effect,move_q,shift,step_shift_reg_nonzero,add_step,step_imulr,lea_word_effect]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,rd,arg2,loadWord,
    leaWord,operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,
    BitVec.add_assoc]

theorem same_trace (eval : Bool) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (work : s.regs.get .r14 = t.regs.get .r14) :
    eventsFor (ops eval) s = eventsFor (ops eval) t := by
  rw [events _ s ls,events _ t lt]
  simp only [log,data,arg2,stack,pc,work]

#print axioms events
#print axioms same_trace

end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
