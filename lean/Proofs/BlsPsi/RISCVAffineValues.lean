import Proofs.BlsPsi.RISCVAffineGeometry
import Proofs.BlsPsi2.ARMAffineStage

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.BlsPsi2 (stateArea xyArea)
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

theorem affine_constants_match {base : Addr} {c : Invocation base} {s : CPU}
    (entry : AffineEntry c s) : AffineConstants c s := by
  let address := affineInverseBase base c.cpu
  have found : Aff s = address := affine_base_agrees entry
  have e : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea address) :=
    fun p hp => entry.ctx.constant p (.inr (.inr (.inr (.inr (.inl hp)))))
  have o : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea address) :=
    fun p hp => entry.ctx.constant p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
  have m : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea address) :=
    fun p hp => entry.ctx.constant p (.inr (.inr (.inr (.inr (.inr (.inr hp))))))
  constructor
  · rw [found,e.limbs c.exponent.extent (by change 48 ≤ 48; decide)]
    exact c.exponentMatch
  · rw [found,o.limbs c.affineOne.extent (by change 48 ≤ 48; decide)]
    exact c.affineOneMatch
  · rw [found,m.limbs c.affinePool.extent (by change 48 ≤ 56; decide)]
    exact c.affinePoolMatch
  · rw [found,show 48#64 = BitVec.ofNat 64 48 from rfl,m.word c.affinePool.extent 48 (by change 56 ≤ 56; decide)]
    exact c.affineInverseMatch

end Crypto.BlsPsi.RISCV64
