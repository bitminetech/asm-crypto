import Proofs.KzgVerifyBlobKzgProofBatch.X86HeaderStart

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 12000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.Poly1305.X86_64 (execute_append)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

open Crypto.Kzg.CellChallenge.X86_64 (load_effect store_effect bswap_step loadQ storeQ observes)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Kzg.Challenge.X86_64 (load_rip_q move_imm_q move_q store_imm_q)
open Crypto.Poly1305.X86_64 (lea_word_effect leaWord)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem Start.trace {s t : Cpu} {p : Placement} {base : Address} {r : Region} {n : Nat}
    {adx : Bool} {a b : Crypto.Baseline.Authority}
    (h : Start p base adx a s r n) (k : Start p base adx b t r n)
    (stack : s.regs.get .rsp = t.regs.get .rsp) : log s = log t := by
  have pc := h.pc.trans k.pc.symm
  have ptr := h.ptr.trans k.ptr.symm
  unfold buffer at ptr
  rw [stack] at ptr
  simp only [log,ops,first,domain,reset,List.cons_append,List.nil_append,eventsFor]
  simp (disch := first | exact h.live | exact k.live | decide) only [
    load_effect,store_effect,lea_word_effect,fromReg,store_imm_q,step_imulr,load_rip_q,move_imm_q,move_q,bswap_step]
  simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,loadQ,storeQ,leaWord,
    Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,BitVec.add_assoc,pc,stack,ptr]

#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
