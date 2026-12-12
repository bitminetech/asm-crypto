import Proofs.BlsKeyValidatePoint.Reference
import Proofs.BlsKeyValidatePoint.X86SubgroupAdmission

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1InSubgroup.X86_64 hiding fullStack instructionBound
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open EthLib.Cryptography.Bls (G1)

structure SubgroupLiterals (adx : Bool) (base : Val) (s : Cpu) : Prop where
  scalarExtent : (scalarLiteralRegion base).Valid
  scalarBytes : ScalarLiteralLoaded base s
  scalarImage : ScalarImage adx base s
  beta : (betaRegion base).Valid
  mul : (mulPool adx base).Valid
  add : (addPool base).Valid
  mulModulus : readWords (byteView s.mem) (mulPool adx base).base = modulusWords
  mulInverse : s.mem.readSize .q ((mulPool adx base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readWords (byteView s.mem) (addPool base).base = modulusWords
  betaValue : fieldValue (byteView s.mem) (betaRegion base).base = fromFp G1.beta

private theorem scalar_literal_preserved {base : Val} {s t : Cpu}
    (valid : (scalarLiteralRegion base).Valid)
    (same : ∀ p, (scalarLiteralRegion base).Contains p → t.mem.read p = s.mem.read p)
    (original : ScalarLiteralLoaded base s) : ScalarLiteralLoaded base t := by
  have word (offset : Nat) (fits : offset + 8 ≤ 32) :=
    read_word_of_frame valid (fun p h => byteView_cells (same p h)) offset fits
  have zero := word 0 (by decide)
  change t.mem.readSize .q (scalarAddress base + 0#64) =
    s.mem.readSize .q (scalarAddress base + 0#64) at zero
  simp only [BitVec.add_zero] at zero
  unfold ScalarLiteralLoaded readLimbs at original ⊢
  unfold scalarLiteralRegion at word
  dsimp only at word
  rw [zero, word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  exact original

private theorem preserve_literals {adx : Bool} {base : Val} {s t : Cpu}
    (original : SubgroupLiterals adx base s)
    (same : ∀ p, literalAt adx base p → t.mem.read p = s.mem.read p) :
    SubgroupLiterals adx base t := by
  have word (r : Region) (v : r.Valid) (part : ∀ p, r.Contains p → literalAt adx base p)
      (offset : Nat) (size : offset + 8 ≤ r.bytes) :=
    read_word_of_frame v (fun p h => byteView_cells (same p (part p h))) offset size
  have words (r : Region) (v : r.Valid) (part : ∀ p, r.Contains p → literalAt adx base p)
      (size : 48 ≤ r.bytes) :=
    words_of_same_cells r v size (fun p h => byteView_cells (same p (part p h)))
  have beta p (h : (betaRegion base).Contains p) : literalAt adx base p := .inr (.inl h)
  have mul p (h : (mulPool adx base).Contains p) : literalAt adx base p := .inr (.inr (.inl h))
  have add p (h : (addPool base).Contains p) : literalAt adx base p := .inr (.inr (.inr (.inl h)))
  refine ⟨original.scalarExtent, scalar_literal_preserved original.scalarExtent (fun p h => same p (.inl h))
    original.scalarBytes, ?_, original.beta, original.mul, original.add, ?_, ?_, ?_, ?_⟩
  · cases adx
    · have facts : StandardScalar.ImageFacts base s := original.scalarImage
      have doubleBorrow op p (h : (Crypto.BlsG1Double.Standard.X86_64.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.doubleBase (pointBase base)) op).Contains p) :
          literalAt false base p :=
        .inr (.inr (.inr (.inr (.inl ⟨op, h⟩))))
      have addBorrow op p (h : (Crypto.BlsG1Add.Standard.X86_64.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base)) op).Contains p) :
          literalAt false base p :=
        .inr (.inr (.inr (.inr (.inr (.inl ⟨op, h⟩)))))
      have oneBorrow p (h : (Crypto.BlsG1Add.Standard.X86_64.oneRegion (Crypto.BlsG1Mul.Standard.X86_64.addBase (pointBase base))).Contains p) :
          literalAt false base p :=
        .inr (.inr (.inr (.inr (.inr (.inr h)))))
      refine (show StandardScalar.ImageFacts base t from
        { facts with doubleModulus := ?_, addModulus := ?_, doubleInverse := ?_, addInverse := ?_, one := ?_ })
      · intro op
        rw [words _ (facts.doublePoolValid op) (doubleBorrow op) (by cases op <;> exact of_decide_eq_true rfl)]
        exact facts.doubleModulus op
      · intro op
        rw [words _ (facts.addPoolValid op) (addBorrow op) (by cases op <;> exact of_decide_eq_true rfl)]
        exact facts.addModulus op
      · rw [word _ (facts.doublePoolValid .mul) (doubleBorrow .mul) 48 (by exact of_decide_eq_true rfl)]
        exact facts.doubleInverse
      · rw [word _ (facts.addPoolValid .mul) (addBorrow .mul) 48 (by exact of_decide_eq_true rfl)]
        exact facts.addInverse
      · rw [words _ facts.oneValid oneBorrow (by exact of_decide_eq_true rfl)]
        exact facts.one
    · have facts : ADXScalar.ImageFacts base s := original.scalarImage
      have doubleBorrow op p (h : (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.doubleBase (pointBase base)) op).Contains p) :
          literalAt true base p :=
        .inr (.inr (.inr (.inr (.inl ⟨op, h⟩))))
      have addBorrow op p (h : (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base)) op).Contains p) :
          literalAt true base p :=
        .inr (.inr (.inr (.inr (.inr (.inl ⟨op, h⟩)))))
      have oneBorrow p (h : (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (Crypto.BlsG1Mul.Standard.X86_64.ADX.addBase (pointBase base))).Contains p) :
          literalAt true base p :=
        .inr (.inr (.inr (.inr (.inr (.inr h)))))
      refine (show ADXScalar.ImageFacts base t from
        { facts with doubleModulus := ?_, addModulus := ?_, doubleInverse := ?_, addInverse := ?_, one := ?_ })
      · intro op
        rw [words _ (facts.doublePoolValid op) (doubleBorrow op) (by cases op <;> exact of_decide_eq_true rfl)]
        exact facts.doubleModulus op
      · intro op
        rw [words _ (facts.addPoolValid op) (addBorrow op) (by cases op <;> exact of_decide_eq_true rfl)]
        exact facts.addModulus op
      · rw [word _ (facts.doublePoolValid .mul) (doubleBorrow .mul) 48 (by exact of_decide_eq_true rfl)]
        exact facts.doubleInverse
      · rw [word _ (facts.addPoolValid .mul) (addBorrow .mul) 48 (by exact of_decide_eq_true rfl)]
        exact facts.addInverse
      · rw [words _ facts.oneValid oneBorrow (by exact of_decide_eq_true rfl)]
        exact facts.one
  · rw [words _ original.mul mul (by cases adx <;> exact of_decide_eq_true rfl)]
    exact original.mulModulus
  · rw [word _ original.mul mul 48 (by cases adx <;> exact of_decide_eq_true rfl)]
    exact original.mulInverse
  · rw [words _ original.add add (by exact of_decide_eq_true rfl)]
    exact original.addModulus
  · unfold fieldValue
    rw [words _ original.beta beta (by exact of_decide_eq_true rfl)]
    exact original.betaValue

def subgroup_caller {adx base rights s prior u es}
    (res : WrapperResources adx base rights s) (static : SubgroupStatic adx base rights s)
    (aligned : (s.regs.get .rsp).toNat % 16 = 8)
    (path : LinkedReplay (family adx base) rights s es u) (entry : SubgroupEntered base s prior u)
    {point : BlsG1Neg.Point} {input : BlsFpNeg.FieldElement}
    (parser : BlsG1Uncompress.reference input = some point)
    (stored : BlsG1Double.readPoint (byteView u.mem) (u.regs.get .rdi) = point)
    (literals : SubgroupLiterals adx (subgroupBase base) s) :
    Caller (subgroupBase base) := by
  have valid := BlsG1Decode.uncompress_point_valid parser
  let inv := subgroup_invocation res static aligned path entry
    (by rw [stored]; exact valid.1) (by rw [stored]; exact valid.2)
  have lit := preserve_literals literals
    (fun p h => path.keeps_unwritable p (static.immutable p (.inr h)))
  exact ⟨adx, inv, lit.scalarExtent, lit.scalarBytes, lit.scalarImage,
    ⟨lit.beta, lit.mul, lit.add, lit.mulModulus, lit.mulInverse, lit.addModulus⟩, lit.betaValue⟩

end Crypto.BlsKeyValidatePoint.X86_64
