import Proofs.KzgFft.Values
import Proofs.KzgBatchInverse.Memory

set_option autoImplicit false
namespace Crypto.Kzg.Fft
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (slot words residue)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open EthLib.Cryptography.Bls (Fr)

structure Request where
  vals : Address
  count : Address
  table : Address
  flag : Address
  k : Nat
  inverse : Bool

namespace Request

def n (r : Request) := 2^r.k
def state (r : Request) : Region := ⟨r.vals,32*r.n⟩
def roots (r : Request) : Region := ⟨r.table,32*r.n⟩
def length (r : Request) : Region := ⟨r.count,8⟩
def mode (r : Request) : Region := ⟨r.flag,8⟩
def shared (r : Request) (p : Address) :=
  r.roots.Contains p ∨ r.length.Contains p ∨ r.mode.Contains p
def writable (r : Request) (p : Address) := r.state.Contains p
def live (r : Request) (p : Address) := r.shared p ∨ r.writable p
def Aligned (r : Request) := r.vals.toNat % 8 = 0 ∧ r.count.toNat % 8 = 0 ∧
  r.table.toNat % 8 = 0 ∧ r.flag.toNat % 8 = 0

structure Valid (r : Request) : Prop where
  positive : 1 ≤ r.k
  fit : r.n * 32 < 2^64
  state : r.state.Valid
  roots : r.roots.Valid
  length : r.length.Valid
  mode : r.mode.Valid
  fixed : ∀ p, r.shared p → ¬r.writable p

structure Inputs (r : Request) (m : Arm64.Memory) : Prop where
  size : m.read64 r.count = BitVec.ofNat 64 r.n
  direction : m.read64 r.flag = if r.inverse then 1#64 else 0#64
  data : Canonical r.state m r.n
  roots : Canonical r.roots m r.n

def answer (r : Request) (m : Arm64.Memory) :=
  reference (words r.state m 0 r.n) (words r.roots m 0 r.n) r.inverse

variable {r : Request} {i j : Nat}

theorem Valid.bound (h : r.Valid) : r.k < 59 := width_bound h.fit

theorem Valid.dataSlot (h : r.Valid) (hi : i < r.n) :
    ∀ p, (slot r.state i).Contains p → r.writable p :=
  regionSlice_inside _ _ _ h.state (by change 32*i+32 ≤ 32*r.n;omega)

theorem Valid.root (h : r.Valid) (hi : i < r.n) :
    ∀ p, (slot r.roots i).Contains p → r.shared p :=
  fun p hp => .inl (regionSlice_inside _ _ _ h.roots (by change 32*i+32 ≤ 32*r.n;omega) p hp)

theorem Valid.below (h : r.Valid) (lt : i < j) (hj : j < r.n) :
    (slot r.state i).Disjoint (slot r.state j) :=
  regionSlices_disjoint _ _ _ _ _ h.state (by omega) (by change 32*j+32 ≤ 32*r.n;omega)

theorem Valid.separate (h : r.Valid) (hi : i < r.n) (hj : j < r.n) (diff : i ≠ j) :
    (slot r.state i).Disjoint (slot r.state j) := by
  rcases Nat.lt_or_gt_of_ne diff with a | a
  · exact h.below a hj
  · exact fun p hp => h.below a hi p ⟨hp.2,hp.1⟩

theorem output {m t : Arm64.Memory} (h : r.Inputs m)
    (out : Represents (cells r.state t)
      (transform (values r.state m (2^r.k)) (values r.roots m (2^r.k)) r.inverse)) :
    words r.state t 0 r.n = r.answer m :=
  read_reference h.data.rep h.roots.rep out

end Request
end Crypto.Kzg.Fft
