import Proofs.KzgRecoverCellsAndKzgProofs.Outcome
import Proofs.KzgBatchImages.Workspace
import Proofs.KzgVerifyBlobKzgProofBatch.ListBuffer
import Proofs.KzgFk20.Request

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open Crypto.Baseline (Address Region)
open VerifyBlobKzgProofBatch (ListBuffer)
open BatchImages.Workspace (slot recovery_extents)
open BatchResult (required)

structure Layout where
  settings : Address
  indices : ListBuffer
  cells : ListBuffer
  work : Address
  result : Address
  proofs : Address

namespace Layout

def setup (l : Layout) : Region := ⟨l.settings,1198368⟩
def scratch (l : Layout) (v : Input) : Region := ⟨l.work,v.capacity⟩
def output (l : Layout) : Region := ⟨l.result,262144⟩
def out (l : Layout) : Region := ⟨l.proofs,6144⟩
def header (l : Layout) : Region := ⟨l.work,8⟩

inductive Source where
  | settings | indices | cells

def source (l : Layout) : Source → Region
  | .settings => l.setup
  | .indices => l.indices.area
  | .cells => l.cells.area

structure Valid (l : Layout) (v : Input) : Prop where
  setup : l.setup.Valid
  indices : l.indices.Valid 8 v.indices.length
  cells : l.cells.Valid 2048 v.cells.size
  storage : (l.scratch v).Valid
  header : 8 ≤ v.capacity
  size : v.capacity < 2^64
  result : l.output.Valid
  proofs : l.out.Valid
  settingsAligned : l.settings.toNat % 8 = 0
  workAligned : l.work.toNat % 8 = 0
  resultAligned : l.result.toNat % 8 = 0
  proofsAligned : l.proofs.toNat % 8 = 0
  separate : l.output.Disjoint l.out
  workResult : (l.scratch v).Disjoint l.output
  workProof : (l.scratch v).Disjoint l.out
  fixed : ∀ i, (l.source i).Disjoint (l.scratch v) ∧ (l.source i).Disjoint l.output ∧
    (l.source i).Disjoint l.out

variable {l : Layout} {v : Input}

/-- RC_EXT supplies the first 4096 coefficients. RC_ROU and the dead
polynomial buffers become FK20's workspace after the inverse coset FFT. -/
def child (l : Layout) (v : Input) : Fk20.Request :=
  ⟨l.settings,(slot (l.scratch v) 262144 131072).base,
    (slot (l.scratch v) 524288 720896).base,l.result,l.proofs⟩

theorem Valid.workspace (h : l.Valid v) (space : required 0 ≤ v.capacity) :
    BatchImages.Workspace.Ready (l.scratch v) v.capacity 0 :=
  ⟨h.storage,h.workAligned,Nat.le_refl _,space⟩

theorem Valid.fk20 (h : l.Valid v) (space : required 0 ≤ v.capacity) :
    (l.child v).Valid ∧ (l.child v).Aligned ∧
    (l.child v).scratch.Disjoint l.header ∧
    (∀ i, (l.child v).scratch.Disjoint (l.source i)) := by
  obtain ⟨coeff,arena,apart,_⟩ := recovery_extents (h.workspace space)
  refine ⟨⟨h.setup,coeff.valid,arena.valid,h.result,h.proofs,?_,?_,?_,h.separate⟩,
    ⟨h.settingsAligned,coeff.aligned,arena.aligned,h.resultAligned,h.proofsAligned⟩,?_,?_⟩
  · rintro p (setup|input) (work|cells|proofs)
    · exact (h.fixed .settings).1 p ⟨setup,arena.inside p work⟩
    · exact (h.fixed .settings).2.1 p ⟨setup,cells⟩
    · exact (h.fixed .settings).2.2 p ⟨setup,proofs⟩
    · exact apart p ⟨input,work⟩
    · exact h.workResult p ⟨coeff.inside p input,cells⟩
    · exact h.workProof p ⟨coeff.inside p input,proofs⟩
  · exact fun p hit => h.workResult p ⟨arena.inside p hit.1,hit.2⟩
  · exact fun p hit => h.workProof p ⟨arena.inside p hit.1,hit.2⟩
  · have eq : l.header = Crypto.HMACSHA256.regionSlice (l.scratch v) 0 8 := by
      simp [Layout.header,scratch,Crypto.HMACSHA256.regionSlice]
    rw [eq]
    exact fun p hit => arena.header p ⟨hit.2,hit.1⟩
  · exact fun i p hit => (h.fixed i).1 p ⟨hit.2,arena.inside p hit.1⟩

theorem finish {m t : Arm64.Memory} (h : Ready v) (good : Canonical v)
    (coeff : Recovered v ((l.child v).coefficients m))
    (done : (l.child v).Result v.setup m t) :
    reference v = (0,some (ExtendedCells.readCells l.output t,Fk20.readProofs l.out t)) := by
  obtain ⟨es,parsed⟩ := ComputeVerifyCellKzgProofBatchChallenge.cells_complete _ good
  obtain ⟨x,hx,result⟩ := reference_fk20 v h.space h.lengths h.lo h.hi h.valid h.ordered es parsed
  have eq := Recovered.unique (x := x) ⟨es,parsed,hx⟩ coeff
  rw [result,eq]
  rw [Fk20.Request.Result,Fk20.reference_eq] at done
  exact congrArg (fun pair => (0,some pair)) (Except.ok.inj done)

#print axioms Valid.fk20
#print axioms finish
end Layout
end Crypto.Kzg.RecoverCellsAndKzgProofs
