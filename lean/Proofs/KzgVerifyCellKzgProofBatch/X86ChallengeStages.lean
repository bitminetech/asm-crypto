import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeMemory

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Arrays (Keep)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)
open Crypto.Kzg.CellChallenge.X86_64 (store_effect)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

def written (s : Cpu) := execute header s
def before (s : Cpu) := execute setup (written s)
def cpu (s : Cpu) := execute ops s

theorem cpu_eq (s : Cpu) : cpu s = execute size (before s) := by
  simp only [cpu,ops,written,before,execute_append]

structure Start (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : Cpu) : Prop where
  done : Proofs.Completed c l v t p ys ps s
  input : Validation.Inputs l v s
  access : Rights c.auth s ops

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Start.initial (h : Start c l v t p ys ps s) :
    Keep s (written s) ∧ (byteView (written s).mem) = Transcript.install l v p (byteView s.mem) ∧
    (written s).rip = s.rip + 68#64 := by
  obtain ⟨keep,mem,next⟩ := header_effect s h.done.live
  refine ⟨keep,?_,next⟩
  · unfold written
    rw [mem,installed h.done h.input]

theorem Start.arguments (h : Start c l v t p ys ps s) :
    Keep s (before s) ∧ (byteView (before s).mem) = Transcript.install l v p (byteView s.mem) ∧
    (before s).rip = s.rip + 87#64 ∧
    (before s).regs.get .rdi = (Transcript.record l v).base ∧
    (before s).regs.get .rsi = (Columns.area l v 9).base ∧
    (before s).regs.get .rdx = (Transcript.field l v).base := by
  obtain ⟨ka,ma,na⟩ := h.initial
  obtain ⟨kb,mb,nb,r,w,f⟩ := setup_effect (written s) (ka.2.2.2.2.2.2.2.trans h.done.live)
  refine ⟨ka.trans kb,?_,?_,?_,?_,?_⟩ <;> unfold before
  · rw [mb,ma]
  · rw [nb,na,BitVec.add_assoc]
    rfl
  · rw [r,ka.2.2.2.2.2.2.1,h.input.work,Transcript.record_base]
    rfl
  · rw [w,ka.1,h.done.state.bind.sp,byteView_read64,ma]
    exact Transcript.work h.done.state.table
  · rw [f,ka.2.2.2.2.2.2.1,h.input.work,Transcript.field_base]
    rfl

#print axioms Start.initial
#print axioms Start.arguments
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
