import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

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

def points (l : Linear) (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + point l)
def scalars (l : Linear) (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + scalar l)
def buffer (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 64#64)
def dest (l : Linear) (s : Cpu) := s.regs.get .r14 + BitVec.ofNat 64 l.result

theorem fetched (l : Linear) (s : Cpu) (live : s.ms = none) :
    let t := execute (fetch l) s
    t.regs.get .rdi = dest l s ∧ t.regs.get .rsi = points l s ∧
    t.regs.get .rdx = scalars l s ∧ t.regs.get .rcx = s.regs.get .r13 ∧
    t.regs.get .r8 = buffer s ∧ t.rip = s.rip+25#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.ms = none := by
  simp only [execute,fetch,move,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [load_word_effect,lea_word_effect,move_q]
  simp (config := {decide := true}) [points,scalars,buffer,dest,Regs.get_set_ne,BitVec.add_assoc,live]

theorem prepared (s : Cpu) (live : s.ms = none) :
    let t := execute (store ++ arrange) s
    t.regs.get .rdi = s.regs.get .rsi ∧ t.regs.get .rsi = s.regs.get .rdx ∧
    t.regs.get .rdx = s.regs.get .r8 ∧ t.regs.get .rcx = s.regs.get .r8 + 8#64 ∧
    t.regs.get .r8 = s.regs.get .rdi ∧ t.rip = s.rip+37#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧
    t.mem = (s.mem.writeSize .q (s.regs.get .r8) (s.regs.get .rcx)).writeSize .q
      (s.regs.get .r8 + 8#64) (37160#64 + (s.regs.get .rcx <<< 5)) := by
  simp only [execute,store,arrange,move,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  rw [store_effect _ _ _ _ _ live,scale_step _ .rcx _ (by exact live) (by decide),
    add_step _ .rcx _ _ (by exact live) rfl,store_effect _ _ _ _ _ (by exact live)]
  simp (disch := exact live) only [lea_word_effect,move_q]
  simp (config := {decide := true}) [Regs.get_set_ne,Cpu.readOperand,Value.trunc_q,
    Flags.shiftCount,BitVec.add_assoc,live]
  rw [BitVec.add_comm (_ <<< _)]

#print axioms fetched
#print axioms prepared
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearArgs
