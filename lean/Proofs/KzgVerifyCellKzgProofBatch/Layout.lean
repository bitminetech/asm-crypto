import Proofs.KzgBatchImages.CellData

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open VerifyBlobKzgProofBatch (ListBuffer)
open BatchImages (CellData)

structure Layout where
  settings : Address
  commitments : ListBuffer
  indices : ListBuffer
  cells : ListBuffer
  proofs : ListBuffer
  work : Address
  result : Address

namespace Layout

def setup (l : Layout) : Region := ⟨l.settings,1198368⟩
def out (l : Layout) : Region := ⟨l.result,8⟩
def scratch (l : Layout) (v : Input) : Region := ⟨l.work,v.capacity⟩
def header (l : Layout) : Region := ⟨l.work,8⟩

inductive Source where
  | settings | commitments | indices | cells | proofs

def source (l : Layout) : Source → Region
  | .settings => l.setup
  | .commitments => l.commitments.area
  | .indices => l.indices.area
  | .cells => l.cells.area
  | .proofs => l.proofs.area

def list (l : Layout) : Counts.Field → ListBuffer
  | .indices => l.indices
  | .cells => l.cells
  | .proofs => l.proofs

def ptr (l : Layout) (k : Counts.Field) := (l.list k).area.base

structure Valid (l : Layout) (v : Input) : Prop where
  settings : l.setup.Valid
  aligned : l.settings.toNat % 8 = 0
  commitments : l.commitments.Valid 48 v.commitments.size
  indices : l.indices.Valid 8 v.indices.length
  cells : l.cells.Valid 2048 v.cells.size
  proofs : l.proofs.Valid 48 v.proofs.size
  storage : (l.scratch v).Valid
  header : 8 ≤ v.capacity
  capacity : v.capacity < 2^64
  workAligned : l.work.toNat % 8 = 0
  out : l.out.Valid
  outAligned : l.result.toNat % 8 = 0
  disjoint : (l.scratch v).Disjoint l.out
  stable : ∀ i, (l.source i).Disjoint (l.scratch v) ∧ (l.source i).Disjoint l.out

structure Space (l : Layout) (v : Input) (k : Stack) : Prop where
  valid : l.Valid v
  room : k.fits
  inputs : ∀ i, k.full.Disjoint (l.source i)
  scratch : k.full.Disjoint (l.scratch v)
  out : k.full.Disjoint l.out

structure Contents (l : Layout) (v : Input) (m : Arm64.Memory) : Prop where
  origin : ∃ raw, TrustedSetupOfBytes.reference raw = .ok v.setup
  settings : TrustedSetupOfBytes.Settings l.settings m v.setup
  commitments : l.commitments.Stored v.commitments.size m
  data : CellData l.indices l.cells (.cell v) m
  proofs : l.proofs.Stored v.proofs.size m
  key : ∀ i (lt : i < v.commitments.size),
    (readWords m (l.commitments.item 48 v.commitments.size i).base).bytes = v.commitments[i]
  proof : ∀ i (lt : i < v.proofs.size),
    (readWords m (l.proofs.item 48 v.proofs.size i).base).bytes = v.proofs[i]
  size : (m.read64 l.work).toNat = v.capacity

variable {l : Layout} {v : Input} {m n : Arm64.Memory}

theorem Valid.header_valid (h : l.Valid v) : l.header.Valid := by
  simpa [regionSlice,scratch,Layout.header] using
    regionSlice_valid (l.scratch v) 0 8 h.storage (show 0 + 8 ≤ v.capacity by simpa using h.header)

theorem Valid.workspace (h : l.Valid v) (space : BatchResult.required v.commitments.size ≤ v.capacity) :
    BatchImages.Workspace.Ready (l.scratch v) v.capacity v.commitments.size :=
  ⟨h.storage,h.workAligned,Nat.le_refl _,space⟩

theorem Contents.keep (h : l.Contents v m) (valid : l.Valid v)
    (same : ∀ i, Unchanged m n (l.source i)) (header : Unchanged m n l.header) : l.Contents v n := by
  refine ⟨h.origin,h.settings.keep valid.settings (same .settings),
    h.commitments.keep valid.commitments (same .commitments),
    h.data.keep (same .indices) (same .cells),h.proofs.keep valid.proofs (same .proofs),?_,?_,
    (congrArg BitVec.toNat (BlsPairingCheck.keep_word header valid.header_valid)).trans h.size⟩
  · intro i lt
    obtain ⟨ok,inside⟩ := valid.commitments.item lt
    exact (congrArg _ (BlsFp12Conjugate.words_agree n m ok ((same .commitments).sub inside))).trans
      (h.key i lt)
  · intro i lt
    obtain ⟨ok,inside⟩ := valid.proofs.item lt
    exact (congrArg _ (BlsFp12Conjugate.words_agree n m ok ((same .proofs).sub inside))).trans
      (h.proof i lt)

def count (l : Layout) (m : Arm64.Memory) := m.read64 (l.commitments.area.base + 16#64)

theorem Contents.capacity (h : l.Contents v m) (valid : l.Valid v) :
    CountFits (l.count m) ∧ ((m.read64 l.work >>> 13).toNat < (l.count m + 256#64).toNat ↔
      v.capacity < BatchResult.required v.commitments.size) := by
  have fit : CountFits (l.count m) := by
    rw [CountFits,count,h.commitments.countField]
    exact valid.commitments.extent
  refine ⟨fit,?_⟩
  rw [capacity_test _ _ fit,h.size,count,h.commitments.countField]

theorem Contents.counts (h : l.Contents v m) (k : Counts.Field) :
    (m.read64 (l.ptr k + 16)).toNat = Counts.Field.size v k := by
  cases k with
  | cells => exact h.data.counts.2
  | indices => exact h.data.counts.1
  | proofs => exact h.proofs.countField

theorem Valid.reads (h : l.Valid v) (read : ∀ i p, (l.source i).Contains p → m.canRead p 1 = true)
    (k : Counts.Field) : m.canRead (l.ptr k + 16) 8 = true := by
  cases k with
  | cells => exact BatchImages.header_read h.cells (read .cells) 16 (by decide)
  | indices => exact BatchImages.header_read h.indices (read .indices) 16 (by decide)
  | proofs => exact BatchImages.header_read h.proofs (read .proofs) 16 (by decide)

#print axioms Valid.workspace
#print axioms Contents.keep
#print axioms Contents.capacity
#print axioms Contents.counts
#print axioms Valid.reads
end Layout
end Crypto.Kzg.VerifyCellKzgProofBatch
