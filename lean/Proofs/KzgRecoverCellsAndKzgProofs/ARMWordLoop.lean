import Proofs.KzgRecoverCellsAndKzgProofs.ARMWordIter

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.WordLoop
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open FactorCall (Keep)
open Transfer (Fits Copied)
open Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift (both_eq)

def trace (b : Site) (s : State) := decodedEvents (code b) s
def after (c : Context) (b : Site) := c.base + (BitVec.ofNat 64 (offset b) + 16#64)

structure At (b : Site) (c : Context) (p q : Address) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset b)
  image : Installed c s
  input : src b s = p
  dest : dst b s = q
  live : s.status = .Running
  access : CopyAccess b s

structure Result (b : Site) (c : Context) (p q : Address) (s : State) (xs : Log) (t : State) : Prop where
  path : Path c s xs t
  keep : Keep s t
  pc : t.pc = after c b
  index : b = .stride → t.readReg64 .x9 = s.readReg64 .x9
  data : Copied p q 32 s.mem t.mem
  length : xs.length = 4

variable {b : Site} {c : Context} {p q : Address} {s t : State}
attribute [local irreducible] copied

theorem At.move (h : At b c p q s) (fit : Fits p q 32) :
    Result b c p q s (trace b s) (copied b s) := by
  obtain ⟨keep,pc,index,mem⟩ := copy_effect b s h.access
  have data : (copied b s).mem =
      Crypto.Kzg.VerifyCellKzgProofBatch.Totals.copied s.mem p q := by
    rw [mem,h.input,h.dest]
    exact both_eq s.mem p q fit.srcValid fit.dstValid fit.separate
  refine ⟨?_,keep,?_,index,?_,?_⟩
  · have live : (copied b s).status = .Running :=
      keep.2.2.2.2.2.2.2.2.2.2.2.trans h.live
    unfold copied at live ⊢
    exact replay b _ h.pc h.image live
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [data]
    exact Short.copiedBytes fit _
  · cases b <;> rfl

theorem At.paired (h : At b c p q s) (g : At b c p q t) (fit : Fits p q 32) (sp : s.sp = t.sp) :
    ∃ xs m n, Result b c p q s xs m ∧ Result b c p q t xs n := by
  have eq : trace b s = trace b t := copy_trace b s t h.access g.access (h.pc.trans g.pc.symm) sp
    (h.input.trans g.input.symm) (h.dest.trans g.dest.symm)
  exact ⟨_,_,_,h.move fit,eq.symm ▸ g.move fit⟩

#print axioms At.move
#print axioms At.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.WordLoop
