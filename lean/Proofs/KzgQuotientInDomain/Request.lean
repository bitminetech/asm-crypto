import Proofs.KzgQuotientInDomain.Roots
import Proofs.KzgBatchInverse.Memory

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.BatchInverse (slot words words_length residue canonical_input)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encode_decodeValue)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Cryptography.Bls (Fr)

structure Request where
  z : Address
  poly : Address
  y : Address
  work : Address
  result : Address

namespace Request

def point (r : Request) : Region := ⟨r.z,32⟩
def input (r : Request) : Region := ⟨r.poly,131072⟩
def value (r : Request) : Region := ⟨r.y,32⟩
def scratch (r : Request) : Region := ⟨r.work,393216⟩
def dest (r : Request) : Region := ⟨r.result,32⟩
def roots (r : Request) := regionSlice r.scratch 0 131072
def factors (r : Request) := regionSlice r.scratch 131072 131072
def reciprocals (r : Request) := regionSlice r.scratch 262144 131072
def shared (r : Request) (p : Address) := r.point.Contains p ∨ r.input.Contains p ∨ r.value.Contains p
def writable (r : Request) (p : Address) := r.scratch.Contains p ∨ r.dest.Contains p
def live (r : Request) (p : Address) := r.shared p ∨ r.writable p
def Aligned (r : Request) := r.z.toNat % 8 = 0 ∧ r.poly.toNat % 8 = 0 ∧ r.y.toNat % 8 = 0 ∧
  r.work.toNat % 8 = 0 ∧ r.result.toNat % 8 = 0

structure Valid (r : Request) : Prop where
  z : r.point.Valid
  poly : r.input.Valid
  y : r.value.Valid
  work : r.scratch.Valid
  result : r.dest.Valid
  fixed : ∀ p, r.shared p → ¬r.writable p
  apart : r.scratch.Disjoint r.dest

def inputs (r : Request) (m : Arm64.Memory) := words r.input m 0 4096
def polynomial (r : Request) (m : Arm64.Memory) := (r.inputs m).map decodeValue
def atZ (r : Request) (m : Arm64.Memory) := decodeValue (residue m r.z)
def atY (r : Request) (m : Arm64.Memory) := decodeValue (residue m r.y)
def answer (r : Request) (m : Arm64.Memory) := reference (residue m r.z) (r.inputs m) (residue m r.y)
structure Canonical (r : Request) (m : Arm64.Memory) : Prop where
  z : residue m r.z < modulus
  y : residue m r.y < modulus
  poly : ∀ w ∈ r.inputs m, w < modulus

variable {r : Request} {m : Arm64.Memory}

theorem Canonical.point_eq (h : r.Canonical m) : encodeValue (r.atZ m) = residue m r.z :=
  encode_decodeValue _ h.z

theorem Canonical.value_eq (h : r.Canonical m) : encodeValue (r.atY m) = residue m r.y :=
  encode_decodeValue _ h.y

theorem Canonical.poly_eq (h : r.Canonical m) : (r.polynomial m).map encodeValue = r.inputs m :=
  canonical_input _ h.poly

theorem poly_length (r : Request) (m : Arm64.Memory) : (r.polynomial m).length = 4096 := by
  rw [polynomial,List.length_map,inputs,words_length]

theorem Canonical.answer_eq (h : r.Canonical m) :
    r.answer m = encodeValue (sum (r.atZ m) (r.atY m) Fr.zero domain
      (r.polynomial m) (inverses (r.atZ m) domain)) := by
  have eq := reference_sum (r.atZ m) (r.atY m) (r.polynomial m)
  rw [h.point_eq,h.poly_eq,h.value_eq] at eq
  exact eq

theorem Valid.roots (h : r.Valid) : r.roots.Valid := regionSlice_valid _ _ _ h.work (by change _ ≤ 393216;decide)
theorem Valid.factors (h : r.Valid) : r.factors.Valid := regionSlice_valid _ _ _ h.work (by change _ ≤ 393216;decide)
theorem Valid.reciprocals (h : r.Valid) : r.reciprocals.Valid := regionSlice_valid _ _ _ h.work (by change _ ≤ 393216;decide)

theorem Valid.separate (h : r.Valid) : r.factors.Disjoint r.reciprocals :=
  regionSlices_disjoint _ _ _ _ _ h.work (by decide) (by change _ ≤ 393216;decide)

end Request
end Crypto.Kzg.QuotientInDomain
