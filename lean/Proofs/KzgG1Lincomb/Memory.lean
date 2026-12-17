import Proofs.KzgG1Lincomb.Layout
import Proofs.KzgQuotientInDomain.Bytes
import Proofs.BlsG1Mul.RISCVStandardInfinity

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
namespace Crypto.Kzg.G1Lincomb
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Outside flip_disjoint residue scalar_same slot)
open Crypto.Kzg.G1Fft (HasPoint same_point scalar_result Frame pointSlot)
open Crypto.BlsG1Double (readPoint pointValue decode coordinates onCurve)
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Base.ByteOrder (toLE)
variable {r : Request} {f : Stack} {m t u : Arm64.Memory} {i j k d : Nat} {a b : Region}

open Crypto.BlsG1Mul.Standard.RISCV64 (InfinityModelLoaded infinity_point_of_model)

theorem infinity {m : Arm64.Memory} (a : Region) (loaded : InfinityModelLoaded m a.base) :
    HasPoint m a G1.zero :=
  HasPoint.from_value (infinity_point_of_model _ _ loaded) (.inl rfl)

theorem byte_at (m : Arm64.Memory) (p : Address) (k : Nat) (hk : k < 32) :
    (m.read8 (p + BitVec.ofNat 64 k)).toNat = G1.windowVal (residue m p) k := by
  have eq : toLE 32 (residue m p) = Crypto.ChaCha20.readBytes m p 32 := by
    rw [Crypto.Kzg.QuotientInDomain.read_scalar,EthLib.Base.ByteOrder.toLE_ofLE]
  have h := congrArg (fun v : Vector UInt8 32 => v[k].toNat) eq
  simp only [toLE,Crypto.ChaCha20.readBytes,Vector.getElem_ofFn,UInt8.toNat_ofNat,
    UInt8.toNat_ofBitVec,Nat.shiftRight_eq_div_pow] at h
  rw [digit,Nat.mul_comm k]
  exact h.symm

def Converted (r : Request) (x : Vector Fr r.n) (m : Arm64.Memory) (j : Nat) :=
  ∀ i : Fin r.n, i.val < j → residue m (r.converted i.val).base = x[i.val].val

variable {x : Vector Fr r.n}
theorem Converted.read (h : Converted r x m r.n) (i : Fin r.n) (hk : k < 32) :
    (m.read8 ((r.converted i.val).base + BitVec.ofNat 64 k)).toNat = (byte x k i).val := by
  rw [byte_at _ _ _ hk,h i i.isLt]
  rfl

theorem Converted.preserve (h : Converted r x m j) (l : Enough r f)
    (same : ∀ i, i < r.n → i < j → ∀ p, (r.converted i).Contains p → t.cells p = m.cells p) :
    Converted r x t j := by
  intro i lt
  rw [scalar_same (l.converted i.isLt).valid rfl (same _ i.isLt lt),h i lt]

theorem Converted.stack (h : Converted r x m j) (l : Enough r f) (frame : Outside f.area m t) :
    Converted r x t j :=
  h.preserve l fun _ hi _ p hp => frame p (l.apart p (.inr (.inl
    (Crypto.HMACSHA256.regionSlice_inside _ _ _ l.valid.scratch (l.converted_fit hi) p hp))))

theorem Converted.write (h : Converted r x m j) (l : Enough r f)
    (hd : d < 258) (frame : Outside (r.place d) m t) : Converted r x t j :=
  h.preserve l fun _ hi _ p hp => frame p (fun q => l.converted_place hi hd p ⟨hp,q⟩)

theorem Converted.add (h : Converted r x m j) (l : Enough r f) (frame : Frame f r.temp m t) :
    Converted r x t j :=
  h.preserve l fun _ hi _ p hp => frame p (fun q => (l.converted hi).above p ⟨hp,q⟩)
    (fun q => l.converted_space hi (by decide : 0 < 258) p ⟨hp,q⟩)

theorem Converted.next (h : Converted r x m j) (l : Enough r f) (hj : j < r.n)
    (frame : Frame f (r.converted j) m t)
    (val : residue t (r.converted j).base = x[j].val) : Converted r x t (j+1) := by
  intro i hi
  by_cases lt : i.val < j
  · rw [scalar_same (l.converted i.isLt).valid rfl (fun p hp => frame p
      (fun q => (l.converted i.isLt).above p ⟨hp,q⟩) (fun q => l.earlier lt hj p ⟨hp,q⟩)),h i lt]
  have eq : i = ⟨j,hj⟩ := Fin.ext (by change i.val = j;omega)
  subst i
  exact val

#print axioms Converted.read
#print axioms infinity
end Crypto.Kzg.G1Lincomb
