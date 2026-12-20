import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearCall

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

open Calculate (move shift add_step)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_q)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem same_trace (l : Linear) (p : Placement) (s t : Cpu)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ptr : buffer s = buffer t) :
    fullLog l p s = fullLog l p t := by
  unfold buffer at ptr
  rw [sp] at ptr
  simp only [fullLog,ops,fetch,store,arrange,move,List.cons_append,List.nil_append,eventsFor]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [
    load_word_effect,lea_word_effect,move_q,store_effect,shift,step_shift_reg_nonzero,add_step]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,loadWord,storeQ,leaWord,
    Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,BitVec.add_assoc,Calls.callPush,pc,sp,ptr]

#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearArgs
