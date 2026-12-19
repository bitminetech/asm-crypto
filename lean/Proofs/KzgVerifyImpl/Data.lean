import Proofs.KzgVerifyImpl.Keep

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

/-- Live values between the straight-line wrapper's calls and stores. -/
inductive Phase where
  | start | negY | canonY | genP | mulP | addP | genH | negH | copy | negZ | canonZ | genQ | mulQ | addQ | count
  deriving DecidableEq

structure AfterStart (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a

structure AfterNegY (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  residue : ScalarAt m l.work (-a.y)

structure AfterCanonY (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  scalar : (readLimbs m l.scalar).value = (-a.y).val

structure AfterGenP (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  scalar : (readLimbs m l.scalar).value = (-a.y).val
  generator : Holds m l.p G1.generator

structure AfterMulP (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  product : Holds m l.work (BlsG1Mul.reference (-a.y).val G1.generator)

structure AfterAddP (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  delta : Holds m l.p (first a)

structure AfterGenH (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  delta : Holds m l.p (first a)
  twist : BlsG2Mul.Holds m l.h G2.generator

structure AfterNegH (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  delta : Holds m l.p (first a)
  negative : BlsG2Mul.Holds m l.h (G1.neg G2.generator)

structure AfterCopy (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  delta : Holds m l.p (first a)
  negative : BlsG2Mul.Holds m l.h (G1.neg G2.generator)
  copied : Holds m l.copy a.proof

structure AfterNegZ (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  delta : Holds m l.p (first a)
  negative : BlsG2Mul.Holds m l.h (G1.neg G2.generator)
  copied : Holds m l.copy a.proof
  residue : ScalarAt m l.work (-a.z)

structure AfterCanonZ (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  delta : Holds m l.p (first a)
  negative : BlsG2Mul.Holds m l.h (G1.neg G2.generator)
  copied : Holds m l.copy a.proof
  scalar : (readLimbs m l.scalar).value = (-a.z).val

structure AfterGenQ (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  delta : Holds m l.p (first a)
  negative : BlsG2Mul.Holds m l.h (G1.neg G2.generator)
  copied : Holds m l.copy a.proof
  scalar : (readLimbs m l.scalar).value = (-a.z).val
  generator : BlsG2Mul.Holds m l.q G2.generator

structure AfterMulQ (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  delta : Holds m l.p (first a)
  negative : BlsG2Mul.Holds m l.h (G1.neg G2.generator)
  copied : Holds m l.copy a.proof
  product : BlsG2Mul.Holds m l.work (BlsG2Mul.reference (-a.z).val G2.generator)

structure AfterAddQ (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  delta : Holds m l.p (first a)
  negative : BlsG2Mul.Holds m l.h (G1.neg G2.generator)
  copied : Holds m l.copy a.proof
  difference : BlsG2Mul.Holds m l.q (second a)

structure AfterCount (l : Layout) (m : Arm64.Memory) (a : Input) : Prop where
  source : Operands l m a
  delta : Holds m l.p (first a)
  negative : BlsG2Mul.Holds m l.h (G1.neg G2.generator)
  copied : Holds m l.copy a.proof
  difference : BlsG2Mul.Holds m l.q (second a)
  count : m.read64 l.pairs = 2#64

def Data (l : Layout) (m : Arm64.Memory) (a : Input) : Phase → Prop
  | .start => AfterStart l m a
  | .negY => AfterNegY l m a
  | .canonY => AfterCanonY l m a
  | .genP => AfterGenP l m a
  | .mulP => AfterMulP l m a
  | .addP => AfterAddP l m a
  | .genH => AfterGenH l m a
  | .negH => AfterNegH l m a
  | .copy => AfterCopy l m a
  | .negZ => AfterNegZ l m a
  | .canonZ => AfterCanonZ l m a
  | .genQ => AfterGenQ l m a
  | .mulQ => AfterMulQ l m a
  | .addQ => AfterAddQ l m a
  | .count => AfterCount l m a

theorem Data.operands {i : Phase} (h : Data l m a i) : Operands l m a := by
  cases i <;> simp only [Data] at h <;> exact h.source

theorem AfterCount.ready (h : AfterCount l m a) : Ready l m a :=
  ⟨h.count,h.delta,h.negative,h.copied,h.difference⟩

#print axioms Data.operands
#print axioms AfterCount.ready

end Crypto.Kzg.VerifyImpl
