import Proofs.KzgG1Fft.Values
import Proofs.KzgBatchInverse.Memory

set_option autoImplicit false
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open EthLib.Cryptography.Bls (Fr)

structure Request where
  vals : Address
  count : Address
  table : Address
  k : Nat

namespace Request

def n (r : Request) := 2^r.k
def state (r : Request) : Region := ⟨r.vals,144*r.n⟩
def roots (r : Request) : Region := ⟨r.table,32*r.n⟩
def length (r : Request) : Region := ⟨r.count,8⟩
def shared (r : Request) (p : Address) :=
  r.roots.Contains p ∨ r.length.Contains p
def writable (r : Request) (p : Address) := r.state.Contains p
def live (r : Request) (p : Address) := r.shared p ∨ r.writable p
def Aligned (r : Request) := r.vals.toNat % 8 = 0 ∧ r.count.toNat % 8 = 0 ∧
  r.table.toNat % 8 = 0

structure Valid (r : Request) : Prop where
  positive : 1 ≤ r.k
  fit : r.n * 144 < 2^64
  state : r.state.Valid
  roots : r.roots.Valid
  length : r.length.Valid
  fixed : ∀ p, r.shared p → ¬r.writable p

structure Inputs (r : Request) (m : Arm64.Memory) : Prop where
  size : m.read64 r.count = BitVec.ofNat 64 r.n
  data : Canonical r.state m r.n
  curve : Curve r.state m r.n
  roots : Crypto.Kzg.Fft.Canonical r.roots m r.n

def Result (r : Request) (m t : Arm64.Memory) :=
  Canonical r.state t r.n ∧ Output r.k (cells r.state m) (factors r.roots m) (cells r.state t)

variable {r : Request} {i j : Nat}

theorem Valid.bound (h : r.Valid) : r.k < 59 := by
  apply Crypto.Kzg.Fft.width_bound
  have hf := h.fit
  unfold n at hf
  omega

theorem Valid.dataSlot (h : r.Valid) (hi : i < r.n) :
    ∀ p, (pointSlot r.state i).Contains p → r.writable p :=
  regionSlice_inside _ _ _ h.state (by change 144*i+144 ≤ 144*r.n;omega)

theorem Valid.root (h : r.Valid) (hi : i < r.n) :
    ∀ p, (Crypto.Kzg.BatchInverse.slot r.roots i).Contains p → r.shared p :=
  fun p hp => .inl (regionSlice_inside _ _ _ h.roots (by change 32*i+32 ≤ 32*r.n;omega) p hp)

theorem Valid.below (h : r.Valid) (lt : i < j) (hj : j < r.n) :
    (pointSlot r.state i).Disjoint (pointSlot r.state j) :=
  regionSlices_disjoint _ _ _ _ _ h.state (by omega) (by change 144*j+144 ≤ 144*r.n;omega)

theorem Valid.separate (h : r.Valid) (hi : i < r.n) (hj : j < r.n) (diff : i ≠ j) :
    (pointSlot r.state i).Disjoint (pointSlot r.state j) := by
  rcases Nat.lt_or_gt_of_ne diff with a | a
  · exact h.below a hj
  · exact fun p hp => h.below a hi p ⟨hp.2,hp.1⟩

theorem result {m t : Arm64.Memory} (can : Canonical r.state t r.n)
    (last : Layer (cells r.state m) (factors r.roots m) r.n 0 r.k (cells r.state t)) :
    r.Result m t := ⟨can,output_of_layer last⟩

end Request
end Crypto.Kzg.G1Fft
