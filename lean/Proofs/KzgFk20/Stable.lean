import Proofs.KzgFk20.Layout
import Proofs.BlsFp2Mul.ScalarMemory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace Crypto.Kzg.Fk20

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlice regionSlices_disjoint)
open Crypto.Kzg.BatchInverse (slot scalar_same)
open Crypto.Kzg.ExtendedCells (readCells readCell)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.G1Fft (same_point pointSlot HasPoint)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Bls (Fr G1)

variable {m n t : Arm64.Memory} {r b : Request} {st : TrustedSetup} {i e : Nat}

namespace Request
theorem Setup.keep (h : Setup b st m) (valid : b.Valid)
    (eq : ∀ p, b.setup.Contains p → n.cells p = m.cells p) : Setup b st n := by
  have same (i : Nat) (hi : i < 4096) :
      Crypto.BlsG1Double.readPoint n (pointSlot b.monomial i).base =
      Crypto.BlsG1Double.readPoint m (pointSlot b.monomial i).base := by
    have fit : 144 * i + 144 ≤ b.monomial.bytes := by
      change 144 * i + 144 ≤ 589824
      omega
    exact same_point (a := pointSlot b.monomial i)
      (regionSlice_valid _ _ _ valid.monomial fit) rfl
      (fun p hp => eq p (valid.monomial_inside p (regionSlice_inside _ _ _ valid.monomial fit p hp)))
  have cells (i : Nat) (hi : i < 4096) : G1Fft.cells b.monomial n i = G1Fft.cells b.monomial m i := by
    rw [G1Fft.cells,G1Fft.cells,same i hi]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [same i hi]
    exact h.data i hi
  · intro i hi
    rw [cells i hi]
    exact h.curve i hi
  · intro i hi
    exact (cells i hi).trans (h.value i hi)

theorem Inputs.linear (h : r.Inputs st m) (he : e < 63)
    (count : m.read64 r.length.base = BitVec.ofNat 64 (width e))
    (size : m.read64 (r.arena e).base = BitVec.ofNat 64 (G1Lincomb.required (width e))) :
    (r.combination e).Inputs m := by
  have hn : width e ≤ 4096 := width_le e
  refine ⟨count,size,?_,?_,?_⟩
  · exact fun i hi => h.setup.data i (Nat.lt_of_lt_of_le hi hn)
  · exact fun i hi => h.setup.curve i (Nat.lt_of_lt_of_le hi hn)
  · intro i hi
    change i < width e at hi
    have bound : start e + i < 4096 := by unfold width at hi;omega
    have eq := h.coeff (start e + i) bound
    simpa only [Fft.cells,combination,G1Lincomb.Request.table,BatchInverse.slot,
      regionSlice,coeffs,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc] using eq

end Request

def Fixed (r : Request) (m n : Arm64.Memory) :=
  ∀ p, r.shared p → n.cells p = m.cells p

theorem Fixed.trans (h : Fixed r m n) (g : Fixed r n t) : Fixed r m t :=
  fun p hp => (g p hp).trans (h p hp)

theorem Fixed.scalar (h : Fixed r m n) (v : r.Valid) (hi : i < 4096) :
    Fft.cells r.input n i = Fft.cells r.input m i := by
  have fit : 32 * i + 32 ≤ r.input.bytes := by change 32 * i + 32 ≤ 131072;omega
  exact scalar_same (a := slot r.input i) (regionSlice_valid _ _ _ v.input fit) rfl
    (fun p hp => h p (.inr (regionSlice_inside _ _ _ v.input fit p hp)))

theorem Fixed.coefficients (h : Fixed r m n) (v : r.Valid) :
    r.coefficients n = r.coefficients m := by
  apply Vector.ext
  intro i hi
  simp only [Request.coefficients,Fft.values,Vector.getElem_ofFn,h.scalar v hi]

theorem Fixed.inputs (h : Fixed r m n) (v : r.Valid) (inp : r.Inputs st m) :
    r.Inputs st n :=
  ⟨inp.setup.keep v (fun p hp => h p (.inl hp)),
    fun i hi => by rw [h.scalar v hi];exact inp.coeff i hi⟩

theorem move_output (valid : b.output.Valid) (same : ∀ p, b.output.Contains p → n.cells p = m.cells p) :
    readCells b.output n = readCells b.output m := by
  have element (k : Nat) (hk : k < 8192) :
      readBytes n (slot b.output k).base 32 = readBytes m (slot b.output k).base 32 := by
    have fits : 32 * k + 32 ≤ b.output.bytes := by change 32 * k + 32 ≤ 262144;omega
    apply Vector.ext
    intro i hi
    simp only [readBytes,Vector.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (same _
      (regionSlice_inside _ _ _ valid fits _ (caller_region_contains_offset _
        (regionSlice_valid _ _ _ valid fits) i hi))))
  apply Array.ext
  · simp [readCells]
  intro i hi hj
  simp only [readCells,Array.size_map,Array.size_range] at hi hj
  simp only [readCells,Array.getElem_map,Array.getElem_range,readCell]
  apply congrArg Vector.flatten
  apply Vector.ext
  intro j h
  simp only [Vector.getElem_ofFn]
  exact element _ (by omega)


theorem move_proof (v : r.Valid) (hi : i < 128)
    (same : ∀ p, (proofSlot r.out i).Contains p → n.cells p = m.cells p) :
    readProof r.out n i = readProof r.out m i := by
  unfold readProof
  rw [Crypto.BlsFp2Mul.read_field_agree (proofSlot r.out i).base (v.proof hi) same]

theorem point_apart (v : r.Valid) (lt : i < e) (he : e < 128) :
    (pointSlot r.points i).Disjoint (pointSlot r.points e) :=
  regionSlices_disjoint _ _ _ _ _ v.points (by omega) (by change 144*e+144 ≤ 18432;omega)

theorem proof_apart (v : r.Valid) (lt : i < e) (he : e < 128) :
    (proofSlot r.out i).Disjoint (proofSlot r.out e) :=
  regionSlices_disjoint _ _ _ _ _ v.out (by omega) (by change 48*e+48 ≤ 6144;omega)

#print axioms Request.Inputs.linear
#print axioms Fixed.inputs
end Crypto.Kzg.Fk20
