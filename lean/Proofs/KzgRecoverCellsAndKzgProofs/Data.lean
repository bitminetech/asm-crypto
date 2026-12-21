import Proofs.KzgBatchImages.CellData
import Proofs.KzgRecoverCellsAndKzgProofs.Layout

set_option autoImplicit false
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Layout

open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open BatchImages (CellData)

structure Space (l : Layout) (v : Input) (k : Stack) : Prop where
  valid : l.Valid v
  room : k.fits
  inputs : ∀ i, k.full.Disjoint (l.source i)
  scratch : k.full.Disjoint (l.scratch v)
  cells : k.full.Disjoint l.output
  proofs : k.full.Disjoint l.out

structure Contents (l : Layout) (v : Input) (m : Arm64.Memory) : Prop where
  origin : ∃ raw, TrustedSetupOfBytes.reference raw = .ok v.setup
  settings : TrustedSetupOfBytes.Settings l.settings m v.setup
  data : CellData l.indices l.cells (.recover v) m
  size : (m.read64 l.work).toNat = v.capacity

variable {l : Layout} {v : Input} {m n : Arm64.Memory}

theorem Valid.header_valid (h : l.Valid v) : l.header.Valid := by
  simpa [regionSlice,scratch,Layout.header] using
    regionSlice_valid (l.scratch v) 0 8 h.storage (show 0 + 8 ≤ v.capacity by simpa using h.header)

theorem Contents.keep (h : l.Contents v m) (valid : l.Valid v)
    (same : ∀ i, Unchanged m n (l.source i)) (header : Unchanged m n l.header) : l.Contents v n :=
  ⟨h.origin,h.settings.keep valid.setup (same .settings),h.data.keep (same .indices) (same .cells),
    (congrArg BitVec.toNat (BlsPairingCheck.keep_word header valid.header_valid)).trans h.size⟩

theorem Contents.counts (h : l.Contents v m) :
    (m.read64 (l.indices.area.base + 16)).toNat = v.indices.length ∧
    (m.read64 (l.cells.area.base + 16)).toNat = v.cells.size := h.data.counts

#print axioms Valid.header_valid
#print axioms Contents.keep
#print axioms Contents.counts
end Crypto.Kzg.RecoverCellsAndKzgProofs.Layout
