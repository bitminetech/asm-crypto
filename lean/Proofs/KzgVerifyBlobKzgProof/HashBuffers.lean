import Proofs.KzgVerifyBlobKzgProof.Annotate
import Proofs.BlsG1Uncompress.ARMBytes

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Within Stack aligned_plus)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ChaCha20 (readBytes)

def Layout.hashWork (l : Layout) := regionSlice l.temp 8 131232
def Layout.hashHeader (l : Layout) := regionSlice l.temp 0 8

variable {l : Layout} {v : Input} {k : Stack} {m : Arm64.Memory} {d : Nat}

theorem Workspace.hashWork (w : Workspace l v) : Within l.hashWork l.temp :=
  regionSlice_inside _ _ _ w.temp (by change 8 + 131232 ≤ 393216;decide)

theorem Workspace.hashHeader (w : Workspace l v) : Within l.hashHeader l.temp :=
  regionSlice_inside _ _ _ w.temp (by change 0 + 8 ≤ 393216;decide)

theorem Workspace.hashWorkAligned (w : Workspace l v) : l.hashWork.base.toNat % 8 = 0 :=
  aligned_plus (a := l.temp.base) (n := 8) w.aligned.2.2.1 (by decide)

def reads (l : Layout) (r : Region) := r = l.source .blob ∨ r = l.source .commitment ∨ r = l.hashHeader

def writes (l : Layout) (k : Stack) (d : Nat) (r : Region) :=
  r = l.worker.slot .z ∨ r = l.hashWork ∨ r = stackRegion k.child d

structure HashBuffers (l : Layout) (k : Stack) (d : Nat) : Prop where
  input : ∀ r, reads l r → r.Valid
  output : ∀ r, writes l k d r → r.Valid
  borrow : ∀ x, writes l k d x → ∀ r, reads l r → x.Disjoint r
  zWork : (l.worker.slot .z).Disjoint l.hashWork
  frameZ : (stackRegion k.child d).Disjoint (l.worker.slot .z)
  frameWork : (stackRegion k.child d).Disjoint l.hashWork

theorem Space.hashBuffers (s : Space l v k) (w : Workspace l v) (fit : d ≤ k.depth) :
    HashBuffers l k d := by
  have frame := Stack.child_in s.room fit
  have work : Within l.hashWork (l.scratch v) := fun p x => w.temp_in p (w.hashWork p x)
  have z : Within (l.worker.slot .z) (l.scratch v) :=
    fun p x => w.valid.area_in w.room p (w.worker.inside .z p x)
  have frameClear (r : Region) (h : Within r (l.scratch v)) :
      (stackRegion k.child d).Disjoint r := fun p x => s.scratch p ⟨frame p x.1,h p x.2⟩
  have zTemp : (l.worker.slot .z).Disjoint l.temp :=
    fun p x => w.worker_temp p ⟨w.worker.inside .z p x.1,x.2⟩
  refine ⟨?_,?_,?_,fun p x => zTemp p ⟨x.1,w.hashWork p x.2⟩,frameClear _ z,frameClear _ work⟩
  · rintro r (rfl|rfl|rfl)
    · exact s.valid.input .blob
    · exact s.valid.input .commitment
    · exact regionSlice_valid _ _ _ w.temp (by change 0 + 8 ≤ 393216;decide)
  · rintro r (rfl|rfl|rfl)
    · exact w.worker.slot .z
    · exact regionSlice_valid _ _ _ w.temp (by change 8 + 131232 ≤ 393216;decide)
    · exact Crypto.HMACSHA256.stackRegion_valid _ _ (fit.trans (Stack.available s.room))
  · intro x hx
    have stable (i : Source) : x.Disjoint (l.source i) := by
      rcases hx with rfl|rfl|rfl
      · exact fun p hit => s.valid.stable i p ⟨hit.2,z p hit.1⟩
      · exact fun p hit => s.valid.stable i p ⟨hit.2,work p hit.1⟩
      · exact fun p hit => s.inputs i p ⟨frame p hit.1,hit.2⟩
    rintro r (rfl|rfl|rfl)
    · exact stable .blob
    · exact stable .commitment
    · rcases hx with rfl|rfl|rfl
      · exact fun p hit => zTemp p ⟨hit.1,w.hashHeader p hit.2⟩
      · exact fun p hit => regionSlices_disjoint l.temp 0 8 8 131232 w.temp (by decide)
          (by change 8 + 131232 ≤ 393216;decide) p ⟨hit.2,hit.1⟩
      · exact frameClear _ (fun p y => w.temp_in p (w.hashHeader p y))

theorem vectorRead (m : Arm64.Memory) (p : Address) {n : Nat} (i : Fin n) :
    m.read8 (p + BitVec.ofNat 64 i.val) = (ByteArray.mk (readBytes m p n).toArray)[i.val]!.toBitVec := by
  have valid : i.val < (ByteArray.mk (readBytes m p n).toArray).size := by
    simpa only [ByteArray.size,Vector.size_toArray] using i.isLt
  rw [getElem!_pos _ i.val valid]
  change _ = (readBytes m p n)[i.val].toBitVec
  simp only [readBytes,Vector.getElem_ofFn,UInt8.toBitVec_ofBitVec]

theorem vectorEqual (m : Arm64.Memory) (p : Address) {n : Nat} (i : Fin n)
    {a : Vector UInt8 n} (eq : readBytes m p n = a) :
    m.read8 (p + BitVec.ofNat 64 i.val) = (ByteArray.mk a.toArray)[i.val]!.toBitVec := by
  subst a
  exact vectorRead m p i

theorem Data.source_bytes (h : Data l v m) (i : Fin 131072) :
    m.read8 (l.blob + BitVec.ofNat 64 i.val) = (ByteArray.mk v.blob.toArray)[i.val]!.toBitVec := by
  exact vectorEqual (n := 131072) m l.blob i (a := v.blob) h.blob

theorem Data.commit_bytes (h : Data l v m) (i : Fin 48) :
    m.read8 (l.commitment + BitVec.ofNat 64 i.val) = (ByteArray.mk v.commitment.toArray)[i.val]!.toBitVec := by
  have data : readBytes m l.commitment 48 = v.commitment :=
    (Crypto.BlsG1Uncompress.ARM64.read_word_bytes m l.commitment).symm.trans h.commitment
  exact vectorEqual (n := 48) m l.commitment i (a := v.commitment) data

#print axioms Workspace.hashWork
#print axioms Workspace.hashHeader
#print axioms Workspace.hashWorkAligned
#print axioms Space.hashBuffers
#print axioms vectorRead
#print axioms vectorEqual
#print axioms Data.source_bytes
#print axioms Data.commit_bytes

end Crypto.Kzg.VerifyBlobKzgProof
