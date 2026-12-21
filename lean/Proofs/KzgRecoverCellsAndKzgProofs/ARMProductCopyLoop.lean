import Proofs.KzgRecoverCellsAndKzgProofs.ARMProductCopyOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.ProductCopy
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open Pointwise (Stage)
open WordLoop (copy_trace copy_effect copied src dst CopyAccess)
open FactorCall (Keep)
open Transfer (Fits Copied)
open Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift (both_eq)

def trace (b : Stage) (s : State) := decodedEvents (code b) s
def after (c : Context) (b : Stage) := c.base + (BitVec.ofNat 64 (offset b) + 16#64)

structure At (b : Stage) (c : Context) (p q : Address) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset b)
  image : Installed c s
  input : src .root s = p
  dest : dst .root s = q
  live : s.status = .Running
  access : CopyAccess .root s

structure Result (b : Stage) (c : Context) (p q : Address) (s : State) (xs : Log) (t : State) : Prop where
  path : Path c s xs t
  keep : Keep s t
  pc : t.pc = after c b
  data : Copied p q 32 s.mem t.mem
  length : xs.length = 4

variable {b : Stage} {c : Context} {p q : Address} {s t : State}
attribute [local irreducible] copied

theorem At.move (h : At b c p q s) (fit : Fits p q 32) :
    Result b c p q s (trace b s) (copied .root s) := by
  obtain ⟨keep,pc,_,mem⟩ := copy_effect .root s h.access
  have data : (copied .root s).mem =
      Crypto.Kzg.VerifyCellKzgProofBatch.Totals.copied s.mem p q := by
    rw [mem,h.input,h.dest]
    exact both_eq s.mem p q fit.srcValid fit.dstValid fit.separate
  refine ⟨?_,keep,?_,?_,?_⟩
  · have live : (copied .root s).status = .Running :=
      keep.2.2.2.2.2.2.2.2.2.2.2.trans h.live
    unfold copied at live ⊢
    exact replay b _ h.pc h.image live
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [data]
    exact Short.copiedBytes fit _
  · cases b <;> rfl

theorem At.paired (h : At b c p q s) (g : At b c p q t) (fit : Fits p q 32) (sp : s.sp = t.sp) :
    ∃ xs m n, Result b c p q s xs m ∧ Result b c p q t xs n := by
  have eq : trace b s = trace b t := copy_trace .root s t h.access g.access (h.pc.trans g.pc.symm) sp
    (h.input.trans g.input.symm) (h.dest.trans g.dest.symm)
  exact ⟨_,_,_,h.move fit,eq.symm ▸ g.move fit⟩

#print axioms At.move
#print axioms At.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.ProductCopy
