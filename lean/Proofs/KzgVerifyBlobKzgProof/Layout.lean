import Proofs.KzgVerifyImpl.Slots
import Proofs.KzgVerifyKzgProof.Material
import Proofs.KzgVerifyBlobKzgProof.Agreement

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within aligned_plus flip)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)

structure Layout where
  settings : Address
  commitment : Address
  blob : Address
  proof : Address
  work : Address
  valid : Address

def Layout.scratch (l : Layout) (v : Input) : Region := ⟨l.work,v.capacity⟩
def Layout.header (l : Layout) : Region := ⟨l.work,8⟩
def Layout.out (l : Layout) : Region := ⟨l.valid,8⟩
def Layout.setup (l : Layout) : Region := ⟨l.settings,1198368⟩
def Layout.worker (l : Layout) : VerifyImpl.Layout := ⟨setupAddress l.settings,l.work + BitVec.ofNat 64 131080,l.valid⟩

inductive Source where
  | settings | commitment | blob | proof

def Layout.source (l : Layout) : Source → Region
  | .settings => l.setup
  | .commitment => ⟨l.commitment,48⟩
  | .blob => ⟨l.blob,131072⟩
  | .proof => ⟨l.proof,48⟩

structure Valid (l : Layout) (v : Input) : Prop where
  input : ∀ i, (l.source i).Valid
  aligned : ∀ i, (l.source i).base.toNat % 8 = 0
  storage : (l.scratch v).Valid
  capacity : v.capacity < 2^64
  header : 8 ≤ v.capacity
  scratchAligned : l.work.toNat % 8 = 0
  out : l.out.Valid
  outAligned : l.valid.toNat % 8 = 0
  disjoint : (l.scratch v).Disjoint l.out
  stable : ∀ i, (l.source i).Disjoint (l.scratch v)
  output : ∀ i, (l.source i).Disjoint l.out

structure Space (l : Layout) (v : Input) (k : Stack) : Prop where
  valid : Valid l v
  room : k.fits
  inputs : ∀ i, k.full.Disjoint (l.source i)
  scratch : k.full.Disjoint (l.scratch v)
  out : k.full.Disjoint l.out

variable {l : Layout} {v : Input} {k : Stack}

theorem Valid.header_valid (h : Valid l v) : l.header.Valid := by
  simpa [regionSlice,Layout.scratch,Layout.header] using
    regionSlice_valid _ 0 8 h.storage (show 0 + 8 ≤ v.capacity by simpa using h.header)

theorem Valid.header_in (h : Valid l v) : Within l.header (l.scratch v) := by
  have eq : l.header = regionSlice (l.scratch v) 0 8 := by simp [Layout.header,regionSlice,Layout.scratch]
  rw [eq]
  exact regionSlice_inside _ _ _ h.storage (by simpa [Layout.scratch] using h.header)

theorem Valid.key_in (h : Valid l v) : Within l.worker.key l.setup :=
  regionSlice_inside l.setup 1179936 288 (h.input .settings) (by decide +kernel : 1179936 + 288 ≤ 1198368)

theorem worker_fits (l : Layout) (ok : required ≤ v.capacity) :
    131080 + 5864 ≤ (l.scratch v).bytes :=
  Nat.le_trans (by decide +kernel : 131080 + 5864 ≤ required) ok

theorem Valid.area_in (h : Valid l v) (ok : required ≤ v.capacity) :
    Within l.worker.state (l.scratch v) :=
  regionSlice_inside (l.scratch v) 131080 5864 h.storage (worker_fits l ok)

theorem Valid.header_area (h : Valid l v) (ok : required ≤ v.capacity) :
    l.header.Disjoint l.worker.state := by
  have eq : l.header = regionSlice (l.scratch v) 0 8 := by simp [Layout.header,regionSlice,Layout.scratch]
  rw [eq]
  exact regionSlices_disjoint _ 0 8 131080 5864 h.storage (by decide +kernel)
    (worker_fits l ok)

theorem Valid.worker (h : Valid l v) (ok : required ≤ v.capacity) : l.worker.Valid :=
  ⟨regionSlice_valid l.setup 1179936 288 (h.input .settings) (by decide +kernel : 1179936 + 288 ≤ 1198368),
   regionSlice_valid (l.scratch v) 131080 5864 h.storage (worker_fits l ok),
   h.out,aligned_plus (a := l.settings) (n := 1179936) (h.aligned .settings) (by decide +kernel),
   aligned_plus (a := l.work) (n := 131080) h.scratchAligned (by decide +kernel),h.outAligned,
   disjoint_subsets (h.stable .settings) h.key_in (h.area_in ok),
   disjoint_subsets (h.output .settings) h.key_in (fun _ hit => hit),
   disjoint_subsets h.disjoint (h.area_in ok) (fun _ hit => hit)⟩

theorem Space.worker (h : Space l v k) (ok : required ≤ v.capacity) {child : Stack}
    (pos : child.sp = k.child) (size : child.size ≤ k.depth) : VerifyImpl.Space l.worker child := by
  have room : child.fits := by
    unfold Stack.fits
    rw [pos]
    exact size.trans (Stack.available h.room)
  have inside : Within child.full k.full := by
    unfold Stack.full
    rw [pos]
    exact Stack.child_in h.room size
  exact ⟨h.valid.worker ok,room,disjoint_subsets (h.inputs .settings) inside h.valid.key_in,
    disjoint_subsets h.scratch inside (h.valid.area_in ok),disjoint_subsets h.out inside (fun _ a => a)⟩

#print axioms Valid.header_valid
#print axioms Valid.header_in
#print axioms Valid.key_in
#print axioms worker_fits
#print axioms Valid.area_in
#print axioms Valid.header_area
#print axioms Valid.worker
#print axioms Space.worker

end Crypto.Kzg.VerifyBlobKzgProof
