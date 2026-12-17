import Reference.KzgG1Fft
import Proofs.KzgBitReversal.ReverseLoop

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Crypto.Kzg.G1Fft
open Crypto.KzgBitReversal (Index reverseLow reverseLow_bound reverseLow_reference reversed)
open EthLib.Cryptography.Bls (Fr G1)
open EthLib.Cryptography.Kzg (everyOther fftG1Vector fftG1)

/-- After j stages, each block contains a transform of one strided subsequence. -/
def subarray {α : Type} (src : Nat → α) (remaining j b : Nat) : Vector α (2^j) :=
  Vector.ofFn fun i => src (reverseLow remaining b + 2^remaining * i.val)

def block (src : Nat → Point) (roots : Nat → Fr) (remaining j b : Nat) : Vector Point (2^j) :=
  fftG1Vector j (subarray src remaining j b) (subarray roots remaining j 0)

theorem alternate {α : Type} (src : Nat → α) (remaining j b : Nat) (t : Fin 2) :
    everyOther (subarray src remaining (j+1) b) t =
      subarray src (remaining+1) j (2*b + t.val) := by
  ext i hi
  simp only [everyOther,subarray,Vector.getElem_ofFn]
  congr 1
  have mod : (2*b + t.val) % 2 = t.val := by omega
  have div : (2*b + t.val) / 2 = b := by omega
  rw [reverseLow,mod,div,Nat.pow_succ]
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.add_comm (reverseLow remaining b)]

theorem initial (src : Nat → Point) (roots : Nat → Fr) (k : Nat) (i : Index k) :
    (block src roots k 0 i.val)[0] = src (reversed k i).val := by
  simp [block,fftG1Vector,subarray,reverseLow_reference]

theorem entire {α : Type} {k : Nat} (src : Nat → α) (v : Vector α (2^k))
    (hv : ∀ i : Index k, src i.val = v[i]) : subarray src 0 k 0 = v := by
  ext i hi
  simp only [subarray,Vector.getElem_ofFn,reverseLow,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
  exact hv ⟨i,hi⟩

private theorem recast {j k : Nat} (eq : j = k)
    (v : Vector Point (2^k)) (r : Vector Fr (2^k)) (a : v.toArray.size = 2^j) (d : r.toArray.size = 2^j) :
    (fftG1Vector k v r).toArray = (fftG1Vector j ⟨v.toArray,a⟩ ⟨r.toArray,d⟩).toArray := by
  subst j
  rfl

theorem terminal {k : Nat} (src : Nat → Point) (roots : Nat → Fr)
    (v : Vector Point (2^k)) (r : Vector Fr (2^k))
    (hv : ∀ i : Index k, src i.val = v[i]) (hr : ∀ i : Index k, roots i.val = r[i]) :
    (block src roots 0 k 0).toArray = reference v.toArray r.toArray := by
  have eq : v.toArray.size = 2 ^ v.toArray.size.log2 ∧ r.toArray.size = v.toArray.size := by
    simp [Nat.log2_two_pow]
  rw [block,entire _ _ hv,entire _ _ hr,reference,fftG1,dif_pos eq]
  exact recast (by rw [Vector.size_toArray,Nat.log2_two_pow]) v r _ _

theorem reversed_zero (m : Nat) : reverseLow m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [reverseLow,ih]

private theorem root_get (roots : Nat → Fr) (m j i : Nat) (hi : i < 2^j) :
    (subarray roots m j 0)[i] = roots (2^m * i) := by
  simp [subarray,reversed_zero]

private theorem spawned {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

variable (src : Nat → Point) (roots : Nat → Fr) (m j b : Nat) (i : Index j)

def product : Point :=
  G1.mul (block src roots (m+1) j (2*b+1))[i] (roots (2^m * i.val))

theorem left :
    (block src roots m (j+1) b)[i.val]'(by rw [Nat.pow_succ];have := i.isLt;omega) =
      G1.add (block src roots (m+1) j (2*b))[i] (product src roots m j b i) := by
  unfold product block
  rw [fftG1Vector,alternate,alternate,alternate]
  simp only [Vector.getElem_ofFn, dif_pos i.isLt, Vector.getElem_map, spawned,root_get]
  rfl

theorem right :
    (block src roots m (j+1) b)[2^j+i.val]'(by rw [Nat.pow_succ];have := i.isLt;omega) =
      G1.add (block src roots (m+1) j (2*b))[i] (G1.neg (product src roots m j b i)) := by
  unfold product block
  rw [fftG1Vector,alternate,alternate,alternate]
  have high : ¬2^j + i.val < 2^j := by omega
  simp only [Vector.getElem_ofFn, dif_neg high, Vector.getElem_map, spawned,
    Nat.add_sub_cancel_left,root_get]
  rfl

#print axioms left
#print axioms right
end Crypto.Kzg.G1Fft
