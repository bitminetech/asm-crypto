import Proofs.KzgG1Lincomb.Complete
import Proofs.KzgG1Fft.Results

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
namespace Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (g1LincombPoints)

variable {n w : Nat}
open Crypto.Baseline (Address Region)
open Crypto.Kzg.G1Fft (pointSlot cells Canonical Curve HasPoint)
open Crypto.Kzg.BatchInverse (slot residue)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsG1Double (readPoint)

structure Request where
  points : Address
  scalars : Address
  count : Address
  work : Address
  result : Address
  n : Nat
  size : Nat

namespace Request

def data (r : Request) : Region := ⟨r.points,144*r.n⟩
def table (r : Request) : Region := ⟨r.scalars,32*r.n⟩
def length (r : Request) : Region := ⟨r.count,8⟩
def scratch (r : Request) : Region := ⟨r.work,r.size⟩
def out (r : Request) : Region := ⟨r.result,144⟩
def shared (r : Request) (p : Address) :=
  r.data.Contains p ∨ r.table.Contains p ∨ r.length.Contains p
def writable (r : Request) (p : Address) := r.scratch.Contains p ∨ r.out.Contains p
def live (r : Request) (p : Address) := r.shared p ∨ r.writable p
def Aligned (r : Request) := r.points.toNat % 8 = 0 ∧ r.scalars.toNat % 8 = 0 ∧
  r.count.toNat % 8 = 0 ∧ r.work.toNat % 8 = 0 ∧ r.result.toNat % 8 = 0

structure Valid (r : Request) : Prop where
  fit : 144*r.n < 2^64
  header : 8 ≤ r.size
  extent : r.size < 2^64
  data : r.data.Valid
  table : r.table.Valid
  length : r.length.Valid
  scratch : r.scratch.Valid
  output : r.out.Valid
  apart : r.scratch.Disjoint r.out
  fixed : ∀ p, r.shared p → ¬r.writable p

def src (r : Request) (m : Arm64.Memory) : Vector Point r.n :=
  Vector.ofFn fun i => cells r.data m i.val

def xs (r : Request) (m : Arm64.Memory) := Crypto.Kzg.Fft.values r.table m r.n

structure Inputs (r : Request) (m : Arm64.Memory) : Prop where
  count : m.read64 r.count = BitVec.ofNat 64 r.n
  size : m.read64 r.work = BitVec.ofNat 64 r.size
  data : Canonical r.data m r.n
  curve : Curve r.data m r.n
  scalars : Crypto.Kzg.Fft.Canonical r.table m r.n

def Result (r : Request) (m t : Arm64.Memory) (code : BitVec 64) :=
  let expected := reference r.size (r.src m).toArray (r.xs m).toArray
  code = expected.1 ∧
    (code = 0 → ∃ v, expected.2 = some v ∧ HasPoint t r.out v) ∧
    (required r.n ≤ r.size → code = 0) ∧ (r.size < required r.n → code = 1)

def converted (r : Request) (i : Nat) := regionSlice r.scratch (8 + 32*i) 32
def space (r : Request) (d : Nat) := regionSlice r.scratch (8 + 32*r.n + 144*d) 144
def temp (r : Request) := r.space 0
def place (r : Request) (d : Nat) := if d = 0 then r.out else r.space d

variable {r : Request} {m t : Arm64.Memory} {i j : Nat}

theorem Valid.count (v : r.Valid) : r.n < 2^64 := by have := v.fit;omega
theorem Valid.total (v : r.Valid) : required r.n < 2^64 := by
  have := v.fit
  unfold required
  omega

theorem Inputs.point (h : r.Inputs m) (i : Fin r.n) :
    HasPoint m (pointSlot r.data i.val) (r.src m)[i.val] := by
  rw [src,Vector.getElem_ofFn]
  exact ⟨h.data _ i.isLt,rfl,h.curve _ i.isLt⟩

theorem short (m t : Arm64.Memory) (small : r.size < required r.n) :
    r.Result m t 1 := by
  simp [Result,acc_short _ _ small,Nat.not_le.mpr small]

theorem success (large : required r.n ≤ r.size)
    (out : HasPoint t r.out (acc (r.src m) (r.xs m) (windows (r.xs m)) (windows (r.xs m)))) :
    r.Result m t 0 := by
  simp [Result,acc_result _ _ large,out,Nat.not_lt.mpr large]

theorem Valid.point (v : r.Valid) (hi : i < r.n) :
    ∀ p, (pointSlot r.data i).Contains p → r.shared p :=
  fun p hp => .inl (regionSlice_inside _ _ _ v.data (by change 144*i+144 ≤ 144*r.n;omega) p hp)

theorem Valid.scalar (v : r.Valid) (hi : i < r.n) :
    ∀ p, (slot r.table i).Contains p → r.shared p :=
  fun p hp => .inr (.inl (regionSlice_inside _ _ _ v.table (by change 32*i+32 ≤ 32*r.n;omega) p hp))

end Request
end Crypto.Kzg.G1Lincomb
