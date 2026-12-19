import Proofs.BlsCoreVerify.Layout
import Proofs.BlsCoreVerify.Agreement
import Proofs.BlsPairingCheck.Records
import Proofs.BlsSkToPk.Memory
import Proofs.BlsAggregateKeys.Operands
import Proofs.BlsHashToG2.Fields

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsCoreVerify

open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 pairingCheck pairFactor)
open EthLib.Cryptography.Bls.Signatures (DST signatureSubgroupCheck)
open Crypto.BlsG2Uncompress (Input)

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Within Unchanged aligned_plus flip)
open EthLib.Cryptography.Bls.Signatures (DST)

open Crypto.BlsG1Double (readPoint pointValue point_value)
open Crypto.BlsFp12Conjugate (copyWords)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)

variable {l : Layout} {m : Arm64.Memory} {a : BlsFpNeg.FieldElement} {sig : Input}

open Crypto.BlsCoreVerifyPoint (pairs encode)

theorem generator {p xy one : Word} (v : (BlsG1Double.pointRegion p).Valid)
    (zv : (BlsFp2Mul.fieldRegion one).Valid)
    (sep : (BlsG1Double.pointRegion p).Disjoint (BlsFp2Mul.fieldRegion one))
    (lit : BlsSkToPk.Literals m xy one) :
    readPoint (BlsSkToPk.install m p xy one) p = encode G1.generator :=
  BlsAggregateKeys.exact_point (BlsSkToPk.installed v zv sep lit)

def packet (l : Layout) (m : Arm64.Memory) :=
  pairs (BlsG2Double.readPoint m l.r) (readPoint m l.neg) (BlsG2Double.readPoint m l.q)

structure Ready (l : Layout) (m : Arm64.Memory) (a : BlsFpNeg.FieldElement) (sig : Input) : Prop where
  checkedKey : Validated a
  valid : BlsG1Neg.Valid (keyPoint a)
  count : m.read64 l.work.base = 2#64
  generator : readPoint m l.g = encode G1.generator
  parsed : BlsG2Uncompress.reference sig = some (BlsG2Double.readPoint m l.r)
  member : G2.inSubgroup (BlsG2Double.decode (BlsG2Double.readPoint m l.r)) = true
  negated : BlsG1Neg.Result (keyPoint a) (readPoint m l.neg)
  projected : BlsHashToG2Point.represents l.msg DST (BlsG2Double.decode (BlsG2Double.readPoint m l.q))
  canonical : BlsG2Mul.Canonical m l.q

theorem Ready.input (h : Ready l m a sig) : BlsPairingCheck.Input l.check m (packet l m) := by
  refine ⟨rfl,h.count,?_⟩
  intro i hi
  change i < 2 at hi
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl|rfl
  · have loc : l.g + 144#64 = l.r := by rw [Layout.g,Layout.r,BitVec.add_assoc]; rfl
    change BlsPairingCheck.readPair m l.g = _ ∧ _
    refine ⟨?_,BlsG1Decode.canonical _,BlsG2Uncompress.output_valid h.parsed⟩
    rw [BlsPairingCheck.readPair,h.generator,loc]
    rfl
  · have loc : l.neg + 144#64 = l.q := by rw [Layout.neg,Layout.q,BitVec.add_assoc]; rfl
    change BlsPairingCheck.readPair m l.neg = _ ∧ _
    refine ⟨?_,BlsG1Neg.output_canonical h.valid h.negated,BlsHashToG2.canonical_point h.canonical⟩
    rw [BlsPairingCheck.readPair,loc]
    rfl

theorem Ready.agreement (h : Ready l m a sig) :
    BlsPairingCheck.reference (packet l m) = reference a l.msg sig := by
  rw [accepted h.checkedKey]
  exact BlsCoreVerifyPoint.accepted h.valid h.negated h.parsed h.member h.projected

#print axioms generator
#print axioms Ready.input
#print axioms Ready.agreement

end Crypto.BlsCoreVerify
