import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeMemory

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Arrays (Keep)
open Arm64 Crypto.ARM64.Imported
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Poly1305.ARM64 (run_append)

def written (s : State) := runDecoded header s
def before (s : State) := runDecoded setup (written s)
def cpu (s : State) := runDecoded ops s

theorem cpu_eq (s : State) : cpu s = runDecoded size (before s) := by
  simp only [cpu,ops,written,before,run_append]

structure Start (c : Context) (l : Layout) (v : Input) (t : State) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : State) : Prop where
  done : Proofs.Completed c l v t p ys ps s
  input : Validation.Inputs l v s
  write : Grants s
  workRead : s.mem.canRead (s.sp + 72#64) 8 = true
  first : s.mem.canRead (Transcript.record l v).base 8 = true
  third : s.mem.canRead ((Transcript.record l v).base + 16#64) 8 = true
  grant : s.mem.canWrite (Columns.area l v 9).base 8 = true

variable {c : Context} {l : Layout} {v : Input} {s t : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Start.initial (h : Start c l v t p ys ps s) :
    Keep s (written s) ∧ (written s).mem = Transcript.install l v p s.mem ∧
    (written s).pc = s.pc + 36#64 ∧
    (written s).readReg64 .x28 = (Transcript.record l v).base := by
  obtain ⟨keep,mem,next,addr⟩ := header_effect s h.write
  refine ⟨keep,?_,next,?_⟩
  · unfold written
    rw [mem,installed h.done h.input]
  · rw [Transcript.record_base,← h.input.work]
    exact addr

theorem Start.arguments (h : Start c l v t p ys ps s) :
    Keep s (before s) ∧ (before s).mem = Transcript.install l v p s.mem ∧
    (before s).pc = s.pc + 52#64 ∧
    (before s).readReg64 .x0 = (Transcript.record l v).base ∧
    (before s).readReg64 .x1 = (Columns.area l v 9).base ∧
    (before s).readReg64 .x2 = (Transcript.field l v).base := by
  obtain ⟨ka,ma,na,addr⟩ := h.initial
  have align : (written s).spAligned = true := by
    simpa only [State.spAligned,ka.1] using h.write.1
  have read : (written s).mem.canRead ((written s).sp + 72#64) 8 = true := by
    rw [ma,ka.1]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 7 _ _ h.workRead
  obtain ⟨kb,mb,nb,r,w,f⟩ := setup_effect (written s) align read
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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
