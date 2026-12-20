import Proofs.KzgVerifyBlobKzgProofBatch.X86HeaderDomain
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader
import Proofs.KzgCellChallenge.X86Domain

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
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

def middle (s : Cpu) := execute domain (initial s)
def out (s : Cpu) := execute reset (middle s)

structure Entry (s : Cpu) (r : Region) (n : Nat) : Prop where
  ptr : buffer s = (work r n).base
  num : count s = BitVec.ofNat 64 n
  constants : Constants (byteView s.mem) r (s.rip+11490#64)
  live : s.ms = none
  slot : ∀ j ∈ [80#64,88#64], (⟨s.regs.get .rsp+j,8⟩ : Region).Valid
  away : ∀ j ∈ [80#64,88#64], (⟨s.regs.get .rsp+j,8⟩ : Region).Disjoint r

variable {s : Cpu} {r : Region} {n cap : Nat}

theorem Entry.result (h : Entry s r n) (ready : Ready r cap n) :
    (out s).regs.get .r13 = BitVec.ofNat 64 n ∧ (out s).rip = s.rip+99#64 ∧
    (out s).regs.get .rsp = s.regs.get .rsp ∧ (out s).ms = none ∧
    byteView (out s).mem = ((init (byteView s.mem) (work r n).base (BitVec.ofNat 64 n)).write64
      (s.regs.get .rsp+88#64) ((work r n).base+56#64)).write64 (s.regs.get .rsp+80#64) 0#64 := by
  obtain ⟨p,c,pc,sp,live,m⟩ := metadata s h.live
  rw [h.ptr] at p m
  obtain ⟨lo,hi⟩ := h.constants.values ready (count s)
  rw [BitVec.add_assoc (s.rip) 11490#64] at hi
  obtain ⟨p',c',pc',sp',live',m'⟩ := domain_effect (initial s) live
    (by rw [byteView_read64,m,pc,BitVec.add_assoc];exact lo)
    (by rw [byteView_read64,byteView_write64,m,p,pc,BitVec.add_assoc s.rip];exact hi)
  change count (initial s) = _ at c
  change count (middle s) = _ at c'
  obtain ⟨y,pos,stack,ok,mem⟩ := reset_effect (middle s) live'
  rw [out,y,c',c,h.num,pos,stack,ok,mem,byteView_write64,byteView_write64]
  unfold middle
  rw [p',pc',sp',m',p,pc,sp,m,c,h.num,initialized]
  simp only [BitVec.add_assoc]
  repeat' constructor

theorem decoded (s : Cpu) : execute ops s = out s := by
  rw [ops,execute_append,execute_append]
  rfl

#print axioms Entry.result
#print axioms decoded
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
