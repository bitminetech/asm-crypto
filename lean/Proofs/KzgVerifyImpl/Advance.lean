import Proofs.KzgVerifyImpl.Data

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (G1 G2 Fp Fr)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsG1Double (readPoint pointValue coordinates)

variable {l : Layout} {k : Stack} {m n : Arm64.Memory} {a : Input}

theorem AfterStart.advance (d : AfterStart l m a) (s : Space l k)
    (u : Update l k .work m n) (out : ScalarAt n l.work (-a.y)) :
    AfterNegY l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   out⟩

theorem AfterNegY.advance (d : AfterNegY l m a) (s : Space l k)
    (u : Update l k .scalar m n) (out : (readLimbs n l.scalar).value = (-a.y).val) :
    AfterCanonY l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   out⟩

theorem AfterCanonY.advance (d : AfterCanonY l m a) (s : Space l k)
    (u : Update l k .p m n) (out : Holds n l.p G1.generator) :
    AfterGenP l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   (u.number s.layout (by decide)).trans d.scalar,
   out⟩

theorem AfterGenP.advance (d : AfterGenP l m a) (s : Space l k)
    (u : Update l k .work m n) (out : Holds n l.work (BlsG1Mul.reference (-a.y).val G1.generator)) :
    AfterMulP l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   out⟩

theorem AfterMulP.advance (d : AfterMulP l m a) (s : Space l k)
    (u : Update l k .p m n) (out : Holds n l.p (first a)) :
    AfterAddP l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   out⟩

theorem AfterAddP.advance (d : AfterAddP l m a) (s : Space l k)
    (u : Update l k .h m n) (out : BlsG2Mul.Holds n l.h G2.generator) :
    AfterGenH l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   u.g1 s.layout .p (by decide) (by decide) d.delta,
   out⟩

theorem AfterGenH.advance (d : AfterGenH l m a) (s : Space l k)
    (u : Update l k .h m n) (out : BlsG2Mul.Holds n l.h (G1.neg G2.generator)) :
    AfterNegH l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   u.g1 s.layout .p (by decide) (by decide) d.delta,
   out⟩

theorem AfterNegH.advance (d : AfterNegH l m a) (s : Space l k)
    (u : Update l k .copy m n) (out : Holds n l.copy a.proof) :
    AfterCopy l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   u.g1 s.layout .p (by decide) (by decide) d.delta,
   u.g2 s.layout .h (by decide) (by decide) d.negative,
   out⟩

theorem AfterCopy.advance (d : AfterCopy l m a) (s : Space l k)
    (u : Update l k .work m n) (out : ScalarAt n l.work (-a.z)) :
    AfterNegZ l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   u.g1 s.layout .p (by decide) (by decide) d.delta,
   u.g2 s.layout .h (by decide) (by decide) d.negative,
   u.g1 s.layout .copy (by decide) (by decide) d.copied,
   out⟩

theorem AfterNegZ.advance (d : AfterNegZ l m a) (s : Space l k)
    (u : Update l k .scalar m n) (out : (readLimbs n l.scalar).value = (-a.z).val) :
    AfterCanonZ l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   u.g1 s.layout .p (by decide) (by decide) d.delta,
   u.g2 s.layout .h (by decide) (by decide) d.negative,
   u.g1 s.layout .copy (by decide) (by decide) d.copied,
   out⟩

theorem AfterCanonZ.advance (d : AfterCanonZ l m a) (s : Space l k)
    (u : Update l k .q m n) (out : BlsG2Mul.Holds n l.q G2.generator) :
    AfterGenQ l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   u.g1 s.layout .p (by decide) (by decide) d.delta,
   u.g2 s.layout .h (by decide) (by decide) d.negative,
   u.g1 s.layout .copy (by decide) (by decide) d.copied,
   (u.number s.layout (by decide)).trans d.scalar,
   out⟩

theorem AfterGenQ.advance (d : AfterGenQ l m a) (s : Space l k)
    (u : Update l k .work m n) (out : BlsG2Mul.Holds n l.work (BlsG2Mul.reference (-a.z).val G2.generator)) :
    AfterMulQ l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   u.g1 s.layout .p (by decide) (by decide) d.delta,
   u.g2 s.layout .h (by decide) (by decide) d.negative,
   u.g1 s.layout .copy (by decide) (by decide) d.copied,
   out⟩

theorem AfterMulQ.advance (d : AfterMulQ l m a) (s : Space l k)
    (u : Update l k .q m n) (out : BlsG2Mul.Holds n l.q (second a)) :
    AfterAddQ l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   u.g1 s.layout .p (by decide) (by decide) d.delta,
   u.g2 s.layout .h (by decide) (by decide) d.negative,
   u.g1 s.layout .copy (by decide) (by decide) d.copied,
   out⟩

theorem AfterAddQ.advance (d : AfterAddQ l m a) (s : Space l k)
    (u : Update l k .count m n) (out : n.read64 l.pairs = 2#64) :
    AfterCount l n a :=
  ⟨u.operands s (by exact True.intro) d.source,
   u.g1 s.layout .p (by decide) (by decide) d.delta,
   u.g2 s.layout .h (by decide) (by decide) d.negative,
   u.g1 s.layout .copy (by decide) (by decide) d.copied,
   u.g2 s.layout .q (by decide) (by decide) d.difference,
   out⟩

#print axioms AfterStart.advance
#print axioms AfterNegY.advance
#print axioms AfterCanonY.advance
#print axioms AfterGenP.advance
#print axioms AfterMulP.advance
#print axioms AfterAddP.advance
#print axioms AfterGenH.advance
#print axioms AfterNegH.advance
#print axioms AfterCopy.advance
#print axioms AfterNegZ.advance
#print axioms AfterCanonZ.advance
#print axioms AfterGenQ.advance
#print axioms AfterMulQ.advance
#print axioms AfterAddQ.advance

end Crypto.Kzg.VerifyImpl
