import Proofs.KzgProofImpl.Reduction
import Proofs.KzgEvaluate.Request
import Proofs.KzgQuotientInDomain.Request
import Proofs.KzgG1Lincomb.Request

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ProofImpl
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Kzg.BatchInverse (words slot residue)
open Crypto.Kzg.QuotientInDomain (domain)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.G1Fft (HasPoint)
open EthLib.Cryptography.Kzg (TrustedSetup g1LincombPoints compressG1)

structure Request where
  settings : Address
  poly : Address
  z : Address
  work : Address
  proof : Address
  y : Address

namespace Request
def setup (r : Request) : Region := ⟨r.settings,1198368⟩
def lagrange (r : Request) : Region := ⟨r.settings,589824⟩
def input (r : Request) : Region := ⟨r.poly,131072⟩
def point (r : Request) : Region := ⟨r.z,32⟩
def scratch (r : Request) : Region := ⟨r.work,1310720⟩
def out (r : Request) : Region := ⟨r.proof,144⟩
def value (r : Request) : Region := ⟨r.y,32⟩
def roots (r : Request) := regionSlice r.scratch 0 131072
def shifted (r : Request) := regionSlice r.scratch 131072 131072
def denom (r : Request) := regionSlice r.scratch 262144 131072
def inverses (r : Request) := regionSlice r.scratch 393216 131072
def quotient (r : Request) := regionSlice r.scratch 524288 131072
def space (r : Request) := regionSlice r.scratch 655360 393216
def length (r : Request) := regionSlice r.scratch 655360 8
def arena (r : Request) := regionSlice r.scratch 655368 168232

def eval (r : Request) : Evaluate.Request := ⟨r.z,r.poly,r.space.base,r.y⟩
def hit (r : Request) (i : Nat) : QuotientInDomain.Request :=
  ⟨(slot r.roots i).base,r.poly,r.y,r.space.base,(slot r.quotient i).base⟩
def batch (r : Request) (count : Address) : BatchInverse.Request :=
  ⟨⟨r.denom.base,count,r.inverses.base⟩,4096⟩
def combination (r : Request) : G1Lincomb.Request :=
  ⟨r.settings,r.quotient.base,r.length.base,r.arena.base,r.proof,4096,168232⟩

def shared (r : Request) (p : Address) := r.setup.Contains p ∨ r.eval.shared p
def writable (r : Request) (p : Address) := r.scratch.Contains p ∨ r.out.Contains p ∨ r.value.Contains p
def live (r : Request) (p : Address) := r.shared p ∨ r.writable p

structure Aligned (r : Request) : Prop where
  setup : r.settings.toNat % 8 = 0
  input : r.poly.toNat % 8 = 0
  point : r.z.toNat % 8 = 0
  scratch : r.work.toNat % 8 = 0
  out : r.proof.toNat % 8 = 0
  value : r.y.toNat % 8 = 0

structure Valid (r : Request) : Prop where
  setup : r.setup.Valid
  input : r.input.Valid
  point : r.point.Valid
  scratch : r.scratch.Valid
  out : r.out.Valid
  value : r.value.Valid
  fixed : ∀ p, r.shared p → ¬r.writable p
  scratchOut : r.scratch.Disjoint r.out
  scratchValue : r.scratch.Disjoint r.value
  apart : r.out.Disjoint r.value

def scalars (r : Request) (m : Arm64.Memory) :=
  quotients (r.eval.atZ m) (r.eval.answer m) (r.eval.polynomial m) domain

structure Setup (r : Request) (st : TrustedSetup) (m : Arm64.Memory) : Prop where
  data : G1Fft.Canonical r.lagrange m 4096
  curve : G1Fft.Curve r.lagrange m 4096
  value : (r.combination.src m).toArray = st.g1LagrangeBrp.toArray

structure Result (r : Request) (st : TrustedSetup) (m t : Arm64.Memory) : Prop where
  value : residue t r.y = encodeValue (r.eval.answer m)
  output : ∃ p, HasPoint t r.out p ∧
    g1LincombPoints st.g1LagrangeBrp.toArray (r.scalars m).toArray = .ok p ∧
    reference st (r.eval.polynomial m).toArray (r.eval.atZ m) =
      .ok (⟨compressG1 p⟩,r.eval.answer m)

variable {r : Request} {st : TrustedSetup} {m n t : Arm64.Memory}

theorem scalars_width (r : Request) (m : Arm64.Memory) : (r.scalars m).length = 4096 :=
  (width _ _ _ _ ((r.eval.poly_length m).trans QuotientInDomain.domain_length.symm)).trans
    QuotientInDomain.domain_length

theorem finish {code : BitVec 64}
    (setup : r.Setup st n)
    (scalars : (r.combination.xs n).toArray = (r.scalars m).toArray)
    (value : residue t r.y = encodeValue (r.eval.answer m))
    (run : r.combination.Result n t code) : r.Result st m t := by
  have room : G1Lincomb.required r.combination.n ≤ r.combination.size := by
    change 8 + 32 * 4096 + 258 * 144 ≤ 168232
    decide
  obtain ⟨p,eq,out⟩ := run.2.1 (run.2.2.1 room)
  have ok : g1LincombPoints (r.combination.src n).toArray (r.combination.xs n).toArray = .ok p := by
    unfold G1Lincomb.reference at eq
    rw [Vector.size_toArray,if_neg (Nat.not_lt.mpr room)] at eq
    split at eq <;> simp_all only [Option.some.injEq,reduceCtorEq]
  rw [setup.value,scalars] at ok
  exact ⟨value,p,out,ok,upstream (r.eval.poly_length m) rfl ok⟩

#print axioms finish
end Request
end Crypto.Kzg.ProofImpl
