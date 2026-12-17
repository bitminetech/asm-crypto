import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
namespace Crypto.Kzg.ComputeBlobKzgProof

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
  value : (b.opening.combination.src m).toArray = st.g1LagrangeBrp.toArray

structure Parsed (b : Buffers) (blob : Blob) (m : Arm64.Memory) : Prop where
  canonical : Canonical b.poly m 4096
  value : blobToPolynomial blob = .ok (Fft.values b.poly m 4096).toArray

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

open Crypto.Kzg.BlobToKzgCommitment (values_array accepted)

theorem Parsed.keep (h : Parsed b blob m) (valid : b.Ready)
    (eq : ∀ p, b.poly.Contains p → n.cells p = m.cells p) : Parsed b blob n := by
  obtain ⟨same,ok⟩ := move_poly valid eq
  refine ⟨ok h.canonical,?_⟩
  rw [h.value]
  change Except.ok (Fft.values b.poly m 4096).toArray = Except.ok (Fft.values b.poly n 4096).toArray
  rw [← values_array,← values_array,same]

theorem Parsed.same (h : Parsed b blob m) (g : Parsed b blob n) :
    Fft.values b.poly m 4096 = Fft.values b.poly n 4096 := by
  have eq := Except.ok.inj (h.value.symm.trans g.value)
  exact Vector.toArray_inj.mp eq


open Crypto.Kzg.BatchInverse (residue words_length)
open Crypto.Kzg.FrSub (modulus ScalarBytes)
open Crypto.Kzg.QuotientInDomain (read_scalar get_words)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Kzg (Bytes48 computeChallenge)
open Crypto.BlsG1Double (readPoint)

theorem Setup.opening (h : Setup b st m) : b.opening.Setup st m :=
  ⟨h.encoded,h.curve,h.value⟩

theorem Parsed.opening (p : Parsed b blob m) :
    blobToPolynomial blob = .ok (b.opening.eval.polynomial m).toArray := by
  change blobToPolynomial blob = .ok ((words b.poly m 0 4096).map FrInverse.decodeValue).toArray
  rw [values_array,p.value]

structure Decoded (b : Buffers) (blob : Blob) (z : Bytes48) (m : Arm64.Memory) : Prop where
  valid : Crypto.KzgValidateG1.status z = 0
  canonical : residue m b.scalar.base < modulus
  value : computeChallenge blob ⟨z⟩ = b.opening.eval.atZ m

variable {z : Bytes48}

theorem Decoded.of_bytes (valid : Crypto.KzgValidateG1.status z = 0)
    (g : readBytes m b.scalar.base 32 = Challenge.referenceBytes blob z) :
    Decoded b blob z m := by
  have eq : residue m b.scalar.base = FrInverse.encodeValue (computeChallenge blob ⟨z⟩) := by
    rw [read_scalar,g,Challenge.referenceBytes_eq_computeChallenge]
    change ofLE (toLE 32 (FrInverse.encodeValue _)) = _
    rw [EthLib.Base.ByteOrder.ofLE_toLE,Nat.mod_eq_of_lt ((FrInverse.encoded_canonical _).trans (by decide))]
  refine ⟨valid,eq.symm ▸ FrInverse.encoded_canonical _,?_⟩
  change _ = FrInverse.decodeValue (residue m b.scalar.base)
  rw [eq,FrInverse.decode_encodeValue]

theorem Decoded.keep (h : Decoded b blob z m) (valid : b.Ready)
    (eq : ∀ p, b.scalar.Contains p → n.cells p = m.cells p) : Decoded b blob z n := by
  have same := scalar_same (a := b.scalar) valid.scalar_valid rfl eq
  refine ⟨h.valid,same.symm ▸ h.canonical,?_⟩
  change _ = FrInverse.decodeValue (residue n b.scalar.base)
  rw [same]
  exact h.value

theorem Decoded.same (h : Decoded b blob z m) (g : Decoded b blob z n) :
    b.opening.eval.atZ m = b.opening.eval.atZ n := h.value.symm.trans g.value

theorem Parsed.inputs (p : Parsed b blob m) (a : Decoded b blob z m) :
    b.opening.eval.Canonical m := by
  refine ⟨a.canonical,?_⟩
  change ∀ w ∈ words b.poly m 0 4096, w < modulus
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have lt : i < 4096 := by rwa [words_length] at hi
  rw [get_words _ _ _ _ _ lt,Nat.zero_add]
  exact p.canonical i lt

theorem Parsed.equal (p : Parsed b blob m) (q : Parsed b blob n) :
    b.opening.eval.polynomial m = b.opening.eval.polynomial n := by
  have eq := Except.ok.inj (p.opening.symm.trans q.opening)
  simpa using congrArg Array.toList eq

structure Computed (b : Buffers) (st : TrustedSetup) (blob : Blob) (z : Bytes48) (m : Arm64.Memory) : Prop where
  valid : Crypto.BlsG1Neg.Valid (readPoint m b.point.base)
  curve : Crypto.BlsG1Double.onCurve (Crypto.BlsG1Double.decode (readPoint m b.point.base))
  equation : reference b.count st blob z = (0,some ⟨Crypto.BlsG1Compress.reference (readPoint m b.point.base)⟩)

theorem computed (valid : b.Ready) (p : Parsed b blob m) (g : Decoded b blob z m)
    (result : b.opening.Result st m n) : Computed b st blob z n := by
  obtain ⟨point,curve,eq⟩ := finished valid.capacity p.opening g.valid g.value result
  exact ⟨point,curve,eq⟩

#print axioms computed
end Crypto.Kzg.ComputeBlobKzgProof
