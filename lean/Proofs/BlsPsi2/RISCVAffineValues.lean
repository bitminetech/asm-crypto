import Proofs.BlsFpPow.RISCVCopyValue
import Proofs.BlsPsi2.RISCVAffineGeometry
import Proofs.BlsPsi2.ARMAffineStage

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)

local notation "Aff" => Crypto.BlsG2Affine.RISCV64.inverseBase

theorem affine_base_agrees {base : Addr} {c : Invocation base} {s : CPU} (entry : AffineEntry c s) :
    Aff s = affineInverseBase base c.cpu := by
  unfold Crypto.BlsG2Affine.RISCV64.inverseBase Crypto.BlsG2Affine.RISCV64.anchor
    affineInverseBase withCode
  rw [entry.pc]
  rfl

theorem affine_multiply_agrees {base : Addr} {c : Invocation base} {s : CPU} (entry : AffineEntry c s)
    (op : Crypto.BlsFp2MulStandard.Operation) :
    Crypto.BlsG2Affine.RISCV64.multiplyPool s op = affineMultiplyPool base c.cpu op := by
  unfold Crypto.BlsG2Affine.RISCV64.multiplyPool affineMultiplyPool Crypto.BlsG2Affine.RISCV64.anchor withCode
  rw [entry.pc]
  rfl

theorem affine_square_agrees {base : Addr} {c : Invocation base} {s : CPU} (entry : AffineEntry c s)
    (op : Crypto.BlsFp2SquareStandard.Operation) :
    Crypto.BlsG2Affine.RISCV64.squarePool s op = affineSquarePool base c.cpu op := by
  unfold Crypto.BlsG2Affine.RISCV64.squarePool affineSquarePool Crypto.BlsG2Affine.RISCV64.anchor withCode
  rw [entry.pc]
  rfl

theorem affine_input_value {base : Addr} {c : Invocation base} {s : CPU} (entry : AffineEntry c s) :
    Crypto.BlsG2Affine.RISCV64.inputPoint s = Crypto.BlsPsi2.readPoint c.cpu.mem (pointArea c.cpu).base := by
  have addr : (Crypto.BlsG2Affine.RISCV64.layout s).inputBase = (pointArea c.cpu).base := entry.input
  change Crypto.BlsPsi2.readPoint s.mem (Crypto.BlsG2Affine.RISCV64.layout s).inputBase = _
  rw [addr]
  apply Crypto.BlsPsi2.ARM64.point_agree c.point.extent
  intro p held
  exact entry.unchanged p (fun stack => c.pointStack p ⟨held,stack⟩)

structure AffineConstants {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  exponent : (readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (Aff s)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  one : (readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (Aff s)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  pool : readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (Aff s)).base = modulusWords
  inverse : s.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (Aff s)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAddMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (Aff s)).base = modulusWords
  inverseNegateMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (Aff s)).base = modulusWords
  multiplyModulus : ∀ op, readLimbs s.mem (Crypto.BlsG2Affine.RISCV64.multiplyPool s op).base = modulusWords
  multiplyInverse : s.mem.read64 ((Crypto.BlsG2Affine.RISCV64.multiplyPool s .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareModulus : ∀ op, readLimbs s.mem (Crypto.BlsG2Affine.RISCV64.squarePool s op).base = modulusWords
  squareInverse : s.mem.read64 ((Crypto.BlsG2Affine.RISCV64.squarePool s .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem affine_constants_match {base : Addr} {c : Invocation base} {s : CPU}
    (entry : AffineEntry c s) : AffineConstants c s := by
  let address := affineInverseBase base c.cpu
  have found : Aff s = address := affine_base_agrees entry
  have held (p : Addr) (h : Crypto.BlsG2Affine.RISCV64.constants (withCode c.cpu (Child.affine.base base)) p) :=
    entry.ctx.constant p (.inr (.inr (.inr (.inr h))))
  have e : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea address) :=
    fun p hp => held p (.inl (.inl hp))
  have o : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea address) :=
    fun p hp => held p (.inl (.inr (.inl hp)))
  have m : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea address) :=
    fun p hp => held p (.inl (.inr (.inr (.inl hp))))
  constructor
  · rw [found,e.limbs c.exponent.extent (by change 48 ≤ 48; decide)]
    exact c.exponentMatch
  · rw [found,o.limbs c.affineOne.extent (by change 48 ≤ 48; decide)]
    exact c.affineOneMatch
  · rw [found,m.limbs c.affinePool.extent (by change 48 ≤ 56; decide)]
    exact c.affinePoolMatch
  · rw [found,show 48#64 = BitVec.ofNat 64 48 from rfl,m.word c.affinePool.extent 48 (by change 56 ≤ 56; decide)]
    exact c.affineInverseMatch
  · rw [found]
    have stable : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea address) :=
      fun p hp => held p (.inl (.inr (.inr (.inr (.inl hp)))))
    exact (stable.limbs c.inverseAdd.extent (by change 48 ≤ 48; decide)).trans c.inverseAddMatch
  · rw [found]
    have stable : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea address) :=
      fun p hp => held p (.inl (.inr (.inr (.inr (.inr hp)))))
    exact (stable.limbs c.inverseNegate.extent (by change 48 ≤ 48; decide)).trans c.inverseNegateMatch
  · intro op
    rw [affine_multiply_agrees entry]
    have stable : ReadSame s.mem c.cpu.mem (affineMultiplyPool base c.cpu op) :=
      fun p hp => held p (.inr (.inl ⟨op,hp⟩))
    exact (stable.limbs (c.multiplyPoolWindow op).extent (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)).trans (c.multiplyModulus op)
  · rw [affine_multiply_agrees entry]
    have stable : ReadSame s.mem c.cpu.mem (affineMultiplyPool base c.cpu .multiply) :=
      fun p hp => held p (.inr (.inl ⟨.multiply,hp⟩))
    exact (stable.word (c.multiplyPoolWindow .multiply).extent 48 (by change 56 ≤ 56; decide)).trans c.multiplyInverse
  · intro op
    rw [affine_square_agrees entry]
    have stable : ReadSame s.mem c.cpu.mem (affineSquarePool base c.cpu op) :=
      fun p hp => held p (.inr (.inr ⟨op,hp⟩))
    exact (stable.limbs (c.squarePoolWindow op).extent (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)).trans (c.squareModulus op)
  · rw [affine_square_agrees entry]
    have stable : ReadSame s.mem c.cpu.mem (affineSquarePool base c.cpu .multiply) :=
      fun p hp => held p (.inr (.inr ⟨.multiply,hp⟩))
    exact (stable.word (c.squarePoolWindow .multiply).extent 48 (by change 56 ≤ 56; decide)).trans c.squareInverse

end Crypto.BlsPsi2.RISCV64
