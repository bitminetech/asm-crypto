import Proofs.KzgVerifyImpl.Agreement
import Proofs.KzgVerifyImpl.Layout
import Proofs.BlsAggregateKeys.Operands
import Proofs.BlsHashToG2.Fields
import Proofs.BlsPairingCheck.Records

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open EthLib.Cryptography.Bls (Fp G1 G2)
open Crypto.BlsG1Double (readPoint pointValue coordinates)
open Crypto.BlsPairingCheck (Pair readPair)

def Holds (m : Arm64.Memory) (p : Word) (g : G1 Fp) := pointValue m p = coordinates g

variable {l : Layout} {m : Arm64.Memory} {a : Input} {p : Word} {g : G1 Fp}

theorem Holds.decode (h : Holds m p g) : BlsG1Affine.decode (readPoint m p) = g := by
  rw [BlsAggregateKeys.exact_point h]
  exact BlsG1Decode.decode_encode g

theorem Holds.canonical (h : Holds m p g) : BlsG1Neg.Valid (readPoint m p) := by
  rw [BlsAggregateKeys.exact_point h]
  exact BlsG1Decode.canonical g

def packet (l : Layout) (m : Arm64.Memory) : List Pair :=
  [readPair m l.p,readPair m l.copy]

structure Ready (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  count : m.read64 l.pairs = 2#64
  delta : Holds m l.p (first a)
  neg : BlsG2Mul.Holds m l.h (G1.neg G2.generator)
  proof : Holds m l.copy a.proof
  difference : BlsG2Mul.Holds m l.q (second a)

theorem Layout.h_offset (l : Layout) : l.p + 144#64 = l.h := by
  rw [Layout.p,Layout.h,BitVec.add_assoc]; rfl

theorem Layout.q_offset (l : Layout) : l.copy + 144#64 = l.q := by
  rw [Layout.copy,Layout.q,BitVec.add_assoc]; rfl

theorem Ready.input (h : Ready l m a) : BlsPairingCheck.Input l.check m (packet l m) := by
  refine ⟨rfl,h.count,?_⟩
  intro i hi
  change i < 2 at hi
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl|rfl
  · change readPair m l.p = readPair m l.p ∧ (readPair m l.p).Valid
    refine ⟨rfl,h.delta.canonical,?_⟩
    rw [readPair,l.h_offset]
    exact BlsHashToG2.canonical_point h.neg.canonical
  · change readPair m l.copy = readPair m l.copy ∧ (readPair m l.copy).Valid
    refine ⟨rfl,h.proof.canonical,?_⟩
    rw [readPair,l.q_offset]
    exact BlsHashToG2.canonical_point h.difference.canonical

theorem Ready.agreement (h : Ready l m a) (hc : BlsG1Double.onCurve a.commitment)
    (hs : BlsG2Double.onCurve a.setup) :
    BlsPairingCheck.reference (packet l m) = reference a := by
  apply agree a hc hs
  · rw [Pair.decode,readPair,l.h_offset]
    exact Prod.ext h.delta.decode h.neg.decode_eq
  · rw [Pair.decode,readPair,l.q_offset]
    exact Prod.ext h.proof.decode h.difference.decode_eq

#print axioms Holds.decode
#print axioms Holds.canonical
#print axioms Layout.h_offset
#print axioms Layout.q_offset
#print axioms Ready.input
#print axioms Ready.agreement

end Crypto.Kzg.VerifyImpl
