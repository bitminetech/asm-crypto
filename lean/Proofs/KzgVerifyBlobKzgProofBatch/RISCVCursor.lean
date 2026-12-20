import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCopyEntry
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptStep

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Cursor
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (Address Region Authority)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute observations)
open PointArgs (Path)
open Loops (Back back)

def next (s : CPU) := execute (back .transcript) s
def log (s : CPU) := observations (back .transcript) s

structure Exit (p : Placement) (base : Address) (r : Region) (n i : Nat) (s : CPU) : Prop where
  valid : (⟨s.reg 2+40,8⟩ : Region).Valid
  away : (⟨s.reg 2+40,8⟩ : Region).Disjoint r
  ptr : s.reg 24#5 = (Transcript.record r n (i+1)).base
  jump : Back .transcript p base i n s

variable {p : Placement} {base : Address} {r : Region} {n i : Nat} {s t : CPU}

theorem Exit.trace (h : Exit p base r n i s) (g : Exit p base r n i t) (sp : s.reg 2#5 = t.reg 2#5) :
    log s = log t :=
  (Loops.same_trace .transcript s t (h.jump.pc.trans g.jump.pc.symm) sp).2

theorem Exit.run (h : Exit p base r n i s) :
    Path p base s (log s) (next s) ∧ (∀ q, r.Contains q → (next s).mem.cells q = s.mem.cells q) ∧
    (next s).reg 24#5 = (Transcript.record r n (i+1)).base := by
  obtain ⟨path,frame⟩ := h.jump.frame r h.valid h.away
  refine ⟨path,frame,?_⟩
  rw [next,Loops.advance]
  rw [← h.ptr]
  simp (config := {decide := true}) [Loops.advanced,CPU.put,CPU.reg]

#print axioms Exit.trace
#print axioms Exit.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Cursor
