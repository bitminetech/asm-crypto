import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderDomain
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader
import Proofs.KzgCellChallenge.RISCVEndian

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute execute_append)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)

def middle (s : CPU) := execute domain (initial s)
def counted (s : CPU) := execute count (middle s)
def out (s : CPU) := execute reset (counted s)

structure Entry (s : CPU) (r : Region) (n : Nat) : Prop where
  ptr : buffer s = (work r n).base
  num : s.reg 23 = BitVec.ofNat 64 n
  constants : Constants s.mem r (s.pc + 9172#64)
  slot : (⟨s.reg 2+40#64,8⟩ : Region).Valid
  away : (⟨s.reg 2+40#64,8⟩ : Region).Disjoint r

variable {s : CPU} {r : Region} {n cap : Nat}

theorem Entry.result (h : Entry s r n) (ready : Ready r cap n) :
    (out s).reg 24 = (work r n).base + 56#64 ∧ (out s).reg 17 = 0#64 ∧
    (out s).reg 23 = BitVec.ofNat 64 n ∧ (out s).pc = s.pc+138#64 ∧
    (out s).reg 2 = s.reg 2 ∧
    (out s).mem = (init s.mem (work r n).base (BitVec.ofNat 64 n)).write64 (s.reg 2+40#64) 0#64 := by
  obtain ⟨p,c,pc,sp,m⟩ := metadata s
  rw [h.ptr] at p m
  obtain ⟨lo,hi⟩ := h.constants.values ready (s.reg 23)
  rw [BitVec.add_assoc (s.pc) 9172#64] at hi
  obtain ⟨p',c',src,pc',sp',m'⟩ := domain_effect (initial s)
    (by rw [m,pc,BitVec.add_assoc];exact lo)
    (by rw [m,p,pc,BitVec.add_assoc s.pc];exact hi)
  obtain ⟨p'',c'',pc'',sp'',m''⟩ := count_effect (middle s)
  obtain ⟨x,i,y,pos,stack,mem⟩ := reset_effect (counted s)
  unfold counted at x i y pos stack mem
  unfold middle at p'' c'' pc'' sp'' m'' x i y pos stack mem
  unfold out counted middle
  rw [x,i,y,pos,stack,mem,m'',p'',c'',pc'',sp'',m',p',src,c',pc',sp',m,p,c,pc,sp,h.num]
  simp only [BitVec.add_assoc]
  repeat' constructor

theorem decoded (s : CPU) : execute ops s = out s := by
  rw [ops,execute_append,execute_append,execute_append]
  rfl

#print axioms Entry.result
#print axioms decoded
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Header
