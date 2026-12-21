import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeMemory

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Arrays (Keep)
open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (li ins lift mov add)
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Poly1305.RISCV64 (execute_append)

def written (s : CPU) := execute header s
def before (s : CPU) := execute setup (written s)
def cpu (s : CPU) := execute ops s

theorem cpu_eq (s : CPU) : cpu s = execute size (before s) := by
  simp only [cpu,ops,written,before,execute_append]

structure Start (c : Context) (l : Layout) (v : Input) (t : CPU) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : CPU) : Prop where
  done : Proofs.Completed c l v t p ys ps s
  input : Validation.Inputs l v s
  access : Crypto.AES128CTR.RISCV64.DataGrants (ops.map Blocks.lower) s

variable {c : Context} {l : Layout} {v : Input} {s t : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Start.initial (h : Start c l v t p ys ps s) :
    Keep s (written s) ∧ (written s).mem = Transcript.install l v p s.mem ∧
    (written s).pc = s.pc + 46#64 ∧
    (written s).reg 26 = (Transcript.record l v).base := by
  obtain ⟨keep,mem,next,addr⟩ := header_effect s
  refine ⟨keep,?_,next,?_⟩
  · unfold written
    rw [mem,installed h.done h.input]
  · rw [Transcript.record_base,← h.input.work]
    exact addr

theorem Start.arguments (h : Start c l v t p ys ps s) :
    Keep s (before s) ∧ (before s).mem = Transcript.install l v p s.mem ∧
    (before s).pc = s.pc + 58#64 ∧
    (before s).reg 10 = (Transcript.record l v).base ∧
    (before s).reg 11 = (Columns.area l v 9).base ∧
    (before s).reg 12 = (Transcript.field l v).base := by
  obtain ⟨ka,ma,na,addr⟩ := h.initial
  obtain ⟨kb,mb,nb,r,w,f⟩ := setup_effect (written s)
  refine ⟨ka.trans kb,?_,?_,?_,?_,?_⟩ <;> unfold before
  · rw [mb,ma]
  · rw [nb,na,BitVec.add_assoc]
    rfl
  · exact r.trans addr
  · rw [w,ka.1,h.done.state.bind.sp,ma]
    exact Transcript.work h.done.state.table
  · rw [f,ka.2.2.2.2.2.2.1,h.input.work,Transcript.field_base]
    rfl

#print axioms Start.initial
#print axioms Start.arguments
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
