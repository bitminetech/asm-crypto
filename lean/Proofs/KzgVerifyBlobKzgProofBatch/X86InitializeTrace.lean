import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeFinish

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Records (Context Events)


open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)
open Calculate (move shift add_step)
open Crypto.Kzg.Challenge.X86_64 (move_q)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

open Crypto.Kzg.CellChallenge.X86_64 (observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

attribute [local irreducible] step

theorem payload_trace (s : Cpu) (live : s.ms = none) :
    eventsFor payload s = record s.rip payload
      [[⟨false,s.regs.get .rsi+8#64,8⟩],[],[⟨false,s.regs.get .rdx+8#64,8⟩],[],[⟨false,s.regs.get .rcx+8#64,8⟩],[],[⟨true,s.regs.get .rsp+72#64,8⟩],[]] := by
  simp only [eventsFor,record,payload,pointer,addReg,List.cons_append,List.nil_append]
  rw [load_word_effect _ .rbp _ _ _ live,add_step _ .rbp _ _ (by exact live) rfl,
    load_word_effect _ .r12 _ _ _ (by exact live),add_step _ .r12 _ _ (by exact live) rfl,
    load_word_effect _ .rax _ _ _ (by exact live),add_step _ .rax _ _ (by exact live) rfl,
    store_effect _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,loadWord,storeQ,
    Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

#print axioms payload_trace

theorem strides_trace (s : Cpu) (live : s.ms = none) :
    eventsFor strides s = record s.rip strides
      [[],[],[],[]] := by
  simp only [eventsFor,record,strides,times,move]
  simp (disch := first | exact live | rfl | decide) only [step_imulr,move_q,shift,lea_word_effect]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,leaWord,
    fromReg,BitVec.add_assoc]

#print axioms strides_trace

theorem slots_trace (s : Cpu) (live : s.ms = none) :
    eventsFor slots s = record s.rip slots
      [[⟨true,s.regs.get .rsp+0#64,8⟩],[],[⟨true,s.regs.get .rsp+8#64,8⟩],[],[⟨true,s.regs.get .rsp+16#64,8⟩],[],[⟨true,s.regs.get .rsp+24#64,8⟩],[],[⟨true,s.regs.get .rsp+32#64,8⟩],[],[⟨true,s.regs.get .rsp+40#64,8⟩],[],[⟨true,s.regs.get .rsp+48#64,8⟩],[],[⟨true,s.regs.get .rsp+56#64,8⟩]] := by
  simp only [eventsFor,record,slots,store]
  simp (disch := exact live) only [store_effect,advance_effect]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,storeQ,
    Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,BitVec.add_assoc,addReg,advance]

#print axioms slots_trace

theorem finish_trace (s : Cpu) (live : s.ms = none) :
    eventsFor finish s = record s.rip finish
      [[],[],[⟨true,s.regs.get .rsp+64#64,8⟩],[⟨true,s.regs.get .rsp+80#64,8⟩]] := by
  simp only [eventsFor,record,finish,times,store]
  simp (disch := first | exact live | rfl | decide) only [step_imulr,step_lea,store_effect]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,storeQ,
    Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

#print axioms finish_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
