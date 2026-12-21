import Proofs.KzgVerifyCellKzgProofBatch.X86SearchData
import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Block

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.CellChallenge.X86_64 (observes)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step)

def accesses (s : Cpu) : Part → List (List Crypto.ARM64.Imported.DataAccess)
  | .reset => [[],[⟨true,(addr s),8⟩]]
  | .test => [[rd (addr s)],[rd (s.regs.get .rsp + 88#64)],[]]
  | .fetch => [[rd (s.regs.get .rsp)],[rd (slot s)]]
  | .advance => [[rd (addr s),⟨true,addr s,8⟩],[]]
  | .insert => [[rd (s.regs.get .rsp)],[⟨true,(slot s),8⟩],[],[⟨true,(s.regs.get .rsp + 88#64),8⟩]]
  | .publish => [[rd (addr s)],[rd (s.regs.get .rsp + 104#64)],[rd (s.regs.get .rsp + 8#64)],[⟨true,(destination s),8⟩]]

theorem trace (p : Part) (s : Cpu) (live : s.ms = none) :
    Native.eventsFor (ops p) s = record s.rip (ops p) (accesses s p) := by
  cases p <;> simp only [ops,Native.eventsFor,record,accesses]
  case' reset => rw [add_step _ _ _ _ live rfl]
  case' advance =>
    have h := increased s live
    unfold inc at h
    rw [h]
  case' insert =>
    simp only [element]
    rw [load_word_effect _ _ _ _ _ live,step_mov_mem_reg _ _ _ (by exact live) rfl,
      add_step _ _ _ _ (by exact live) rfl]
  all_goals try simp (disch := exact live) only [load_word_effect]
  all_goals simp (config := {decide := true}) [Native.data,observes,localAccesses,operandAccess,
    dataAccesses,rd,Regs.get_set_ne,loadWord,fromReg,Ea.addr,Ea.offset,Size.bytes,
    addr,slot,cursor,destination,row,element,Scale.toVal,X86.step,Cpu.stopped,live,
    Cpu.setRip,Cpu.setFlags,BitVec.add_assoc]

#print axioms trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Block
