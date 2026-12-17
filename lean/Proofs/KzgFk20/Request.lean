import Proofs.KzgFk20.Transform
import Proofs.KzgG1Lincomb.Request
import Proofs.KzgBlobToKzgCommitment.Reference

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
namespace Crypto.Kzg.Fk20

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Kzg.G1Fft (pointSlot cells HasPoint Canonical Curve)
open EthLib.Cryptography.Kzg (TrustedSetup g1LincombPoints)
open EthLib.Cryptography.Bls (Fr G1)

structure Request where
  settings : Address
  coeff : Address
  work : Address
  result : Address
  proofs : Address

def start (e : Nat) := 64 * (e+1)
def width (e : Nat) := 4096 - start e

namespace Request

def setup (r : Request) : Region := ⟨r.settings,1198368⟩
def monomial (r : Request) := regionSlice r.setup 589824 589824
def input (r : Request) : Region := ⟨r.coeff,131072⟩
def scratch (r : Request) : Region := ⟨r.work,720896⟩
def output (r : Request) : Region := ⟨r.result,262144⟩
def out (r : Request) : Region := ⟨r.proofs,6144⟩

def extended (r : Request) := regionSlice r.scratch 0 262144
def table (r : Request) := regionSlice r.scratch 262144 262144
def points (r : Request) := regionSlice r.scratch 524288 18432
def roots (r : Request) := regionSlice r.scratch 542720 4096
def length (r : Request) := regionSlice r.scratch 548864 8
def arena (r : Request) (e : Nat) :=
  regionSlice r.scratch 548872 (G1Lincomb.required (width e))

def coeffs (r : Request) (e : Nat) := regionSlice r.input (32 * start e) (32 * width e)
def bases (r : Request) (e : Nat) := regionSlice r.monomial 0 (144 * width e)

def combination (r : Request) (e : Nat) : G1Lincomb.Request :=
  ⟨r.monomial.base,(r.coeffs e).base,r.length.base,(r.arena e).base,
    (pointSlot r.points e).base,width e,G1Lincomb.required (width e)⟩

def fft (r : Request) (count : Address) : G1Fft.Request :=
  ⟨r.points.base,count,r.roots.base,7⟩

def shared (r : Request) (p : Address) := r.setup.Contains p ∨ r.input.Contains p
def writable (r : Request) (p : Address) :=
  r.scratch.Contains p ∨ r.output.Contains p ∨ r.out.Contains p
def live (r : Request) (p : Address) := r.shared p ∨ r.writable p

structure Aligned (r : Request) : Prop where
  setup : r.settings.toNat % 8 = 0
  input : r.coeff.toNat % 8 = 0
  scratch : r.work.toNat % 8 = 0
  output : r.result.toNat % 8 = 0
  out : r.proofs.toNat % 8 = 0

structure Valid (r : Request) : Prop where
  setup : r.setup.Valid
  input : r.input.Valid
  scratch : r.scratch.Valid
  output : r.output.Valid
  out : r.out.Valid
  fixed : ∀ p, r.shared p → ¬r.writable p
  scratchOutput : r.scratch.Disjoint r.output
  scratchOut : r.scratch.Disjoint r.out
  apart : r.output.Disjoint r.out

def coefficients (r : Request) (m : Arm64.Memory) := Fft.values r.input m 4096

structure Setup (r : Request) (st : TrustedSetup) (m : Arm64.Memory) : Prop where
  data : Canonical r.monomial m 4096
  curve : Curve r.monomial m 4096
  value : ∀ i, (h : i < 4096) → cells r.monomial m i = st.g1Monomial[i]

structure Inputs (r : Request) (st : TrustedSetup) (m : Arm64.Memory) : Prop where
  setup : r.Setup st m
  coeff : Fft.Canonical r.input m 4096

def Result (r : Request) (st : TrustedSetup) (m t : Arm64.Memory) :=
  reference st (r.coefficients m) =
    .ok (ExtendedCells.readCells r.output t, readProofs r.out t)

variable {r : Request} {st : TrustedSetup} {m t : Arm64.Memory} {e : Nat}

theorem cell_result (result : ExtendedCells.Answer r.input r.extended r.table r.output m t) :
    ExtendedCells.readCells r.output t =
      EthLib.Cryptography.Kzg.cellsOfExtendedEvaluations
        (EthLib.Cryptography.Kzg.extendedEvaluations (r.coefficients m).toArray) := by
  rw [result.bytes,ExtendedCells.reference,ExtendedCells.evaluations,
    BlobToKzgCommitment.values_array]
  rfl

theorem finish
    (output : ExtendedCells.readCells r.output t =
      EthLib.Cryptography.Kzg.cellsOfExtendedEvaluations
        (EthLib.Cryptography.Kzg.extendedEvaluations (r.coefficients m).toArray))
    (answer : readProofs r.out t = Fk20.proofs (padded st (r.coefficients m))) :
    r.Result st m t := by
  rw [Result,output,answer,reference_eq]

theorem Setup.combine (h : r.Setup st m) (e : Nat) :
    ((r.combination e).src m).toArray = st.g1Monomial.toArray.extract 0 (width e) := by
  have hn : width e ≤ 4096 := Nat.sub_le _ _
  apply Array.ext
  · simp only [Vector.size_toArray,Array.size_extract,combination]
    change width e = min (width e) 4096 - 0
    omega
  · intro i hi hj
    have lt : i < width e := by simpa only [Vector.size_toArray,combination] using hi
    simp only [G1Lincomb.Request.src,Vector.getElem_toArray,Vector.getElem_ofFn,
      Array.getElem_extract,Nat.zero_add]
    exact h.value i (lt.trans_le hn)

theorem combination_scalars (r : Request) (m : Arm64.Memory) (e : Nat) :
    ((r.combination e).xs m).toArray = (r.coefficients m).toArray.extract (start e) 4096 := by
  apply Array.ext
  · simp only [G1Lincomb.Request.xs,Vector.size_toArray,Array.size_extract,combination,coefficients]
    rfl
  · intro i hi hj
    simp only [G1Lincomb.Request.xs,coefficients,Fft.values,Vector.getElem_toArray,Vector.getElem_ofFn,
      Array.getElem_extract,Fft.cells,G1Lincomb.Request.table,BatchInverse.slot,regionSlice,combination,coeffs,
      Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem combine_result (h : r.Setup st m) (he : e < 63) {code : BitVec 64}
    (result : (r.combination e).Result m t code) :
    code = 0 ∧ HasPoint t (pointSlot r.points e) (shift st (r.coefficients m) e) := by
  have room : G1Lincomb.required (r.combination e).n ≤ (r.combination e).size := Nat.le_refl _
  have ok := result.2.2.1 room
  obtain ⟨p,hp,out⟩ := result.2.1 ok
  have positive : (r.combination e).n ≠ 0 := by
    change 4096 - 64 * (e+1) ≠ 0
    omega
  unfold G1Lincomb.reference at hp
  rw [Vector.size_toArray,if_neg (Nat.not_lt.mpr room)] at hp
  simp only [g1LincombPoints,Vector.size_toArray,ne_eq,not_true_eq_false,
    positive,if_false,Bind.bind,Except.bind,pure,Except.pure] at hp
  rw [h.combine e,combination_scalars] at hp
  cases Option.some.inj hp
  exact ⟨ok,out⟩

#print axioms combine_result
end Request
end Crypto.Kzg.Fk20
