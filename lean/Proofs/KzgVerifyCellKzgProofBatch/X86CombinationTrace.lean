import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationFetch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)
open VerifyBlobKzgProofBatch.X86_64.Calculate (move shift add_step)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect eventsFor observes)
open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem same_trace (k : Linear) (s t : Cpu)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ptr : word s 80 = word t 80) :
    Native.eventsFor (code k) s = Native.eventsFor (code k) t := by
  cases k
  all_goals
    unfold word at ptr
    rw [sp] at ptr
    simp only [code,fetch,store,arrange,move,List.cons_append,List.nil_append,Native.eventsFor]
  all_goals simp (disch := first | exact ls | exact lt | decide | rfl) only [
    load_word_effect,lea_word_effect,move_imm_d,move_q,store_effect,shift,step_shift_reg_nonzero,add_step]
  all_goals simp (config := {decide := true}) [Native.data,observes,localAccesses,dataAccesses,operandAccess,
    loadWord,storeQ,leaWord,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,BitVec.add_assoc,pc,sp]
  all_goals exact ptr

#print axioms same_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
