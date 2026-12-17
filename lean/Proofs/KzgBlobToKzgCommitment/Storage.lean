import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
namespace Crypto.Kzg.BlobToKzgCommitment

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.Kzg.BatchInverse (slot scalar_same words words_same)
open Crypto.Kzg.Fft (Canonical cells)
open Crypto.Kzg.ExtendedCells (readCells readCell)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.ChaCha20 (readBytes)
variable {m n : Arm64.Memory} {b : Buffers}

theorem move_poly (valid : b.Ready) (same : ∀ p, b.poly.Contains p → n.cells p = m.cells p) :
    words b.poly n 0 4096 = words b.poly m 0 4096 ∧
    (Canonical b.poly m 4096 → Canonical b.poly n 4096) := by
  have fits (i : Nat) (hi : i < 4096) : 32 * i + 32 ≤ b.poly.bytes := by
    change 32 * i + 32 ≤ 131072
    omega
  have eq (i : Nat) (hi : i < 4096) (p : Address) (hit : (slot b.poly i).Contains p) :
      n.cells p = m.cells p :=
    same p (regionSlice_inside _ _ _ valid.poly_valid (fits i hi) p hit)
  constructor
  · exact words_same valid.poly_valid _ _ (by change 32 * (0 + 4096) ≤ 131072;decide)
      (fun i _ hi => eq i hi)
  · intro h i hi
    rw [cells,scalar_same (a := slot b.poly i) (regionSlice_valid _ _ _ valid.poly_valid (fits i hi)) rfl (eq i hi)]
    exact h i hi


open EthLib.Cryptography.Kzg (TrustedSetup Blob blobToPolynomial)
open Crypto.Kzg.G1Fft (same_point pointSlot)

structure Setup (b : Buffers) (st : TrustedSetup) (m : Arm64.Memory) : Prop where
  encoded : G1Fft.Canonical b.lagrange m 4096
  curve : G1Fft.Curve b.lagrange m 4096
  value : (b.combination.src m).toArray = st.g1LagrangeBrp.toArray

structure Parsed (b : Buffers) (blob : Blob) (m : Arm64.Memory) : Prop where
  canonical : Canonical b.poly m 4096
  value : blobToPolynomial blob = .ok (b.combination.xs m).toArray

variable {st : TrustedSetup} {blob : Blob}

theorem Setup.keep (h : Setup b st m) (valid : b.Valid)
    (eq : ∀ p, b.setup.Contains p → n.cells p = m.cells p) : Setup b st n := by
  have same (i : Nat) (hi : i < 4096) :
      Crypto.BlsG1Double.readPoint n (pointSlot b.lagrange i).base =
      Crypto.BlsG1Double.readPoint m (pointSlot b.lagrange i).base := by
    have fit : 144 * i + 144 ≤ b.lagrange.bytes := by
      change 144 * i + 144 ≤ 589824
      omega
    exact same_point (a := pointSlot b.lagrange i)
      (regionSlice_valid _ _ _ valid.lagrange_valid fit) rfl
      (fun p hp => eq p (valid.lagrange_inside p (regionSlice_inside _ _ _ valid.lagrange_valid fit p hp)))
  have cells (i : Nat) (hi : i < 4096) : G1Fft.cells b.lagrange n i = G1Fft.cells b.lagrange m i := by
    rw [G1Fft.cells,G1Fft.cells,same i hi]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [same i hi]
    exact h.encoded i hi
  · intro i hi
    rw [cells i hi]
    exact h.curve i hi
  · rw [← h.value]
    apply congrArg Vector.toArray
    apply Vector.ext
    intro i hi
    rw [G1Lincomb.Request.src,G1Lincomb.Request.src,Vector.getElem_ofFn,Vector.getElem_ofFn]
    exact cells i hi

theorem Parsed.keep (h : Parsed b blob m) (valid : b.Ready)
    (eq : ∀ p, b.poly.Contains p → n.cells p = m.cells p) : Parsed b blob n := by
  obtain ⟨same,ok⟩ := move_poly valid eq
  refine ⟨ok h.canonical,?_⟩
  rw [h.value]
  change Except.ok (Fft.values b.poly m 4096).toArray = Except.ok (Fft.values b.poly n 4096).toArray
  rw [← values_array,← values_array,same]

theorem Parsed.same (h : Parsed b blob m) (g : Parsed b blob n) :
    b.combination.xs m = b.combination.xs n := by
  have eq := Except.ok.inj (h.value.symm.trans g.value)
  exact Vector.toArray_inj.mp eq

theorem inputs (h : Setup b st m) (p : Parsed b blob m)
    (count : m.read64 b.length.base = 4096#64)
    (work : m.read64 b.arena.base = 168232#64) :
    b.combination.Inputs m :=
  ⟨count,work,h.encoded,h.curve,p.canonical⟩

theorem compressed (h : Setup b st m) (p : Parsed b blob m)
    (fit : required ≤ b.count) {code : BitVec 64}
    (result : b.combination.Result m n code) :
    code = 0 ∧ Crypto.BlsG1Neg.Valid (Crypto.BlsG1Double.readPoint n b.point.base) ∧
    reference b.count st blob =
      (0, some ⟨Crypto.BlsG1Compress.reference (Crypto.BlsG1Double.readPoint n b.point.base)⟩) := by
  obtain ⟨ok,canon,_,out⟩ := finished fit
    (by change G1Lincomb.required 4096 ≤ 168232;decide) h.value p.value result
  exact ⟨ok,canon,out⟩

#print axioms compressed
end Crypto.Kzg.BlobToKzgCommitment
