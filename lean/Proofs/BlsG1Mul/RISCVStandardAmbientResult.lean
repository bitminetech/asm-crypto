import Proofs.BlsG1Mul.RISCVStandardAmbientSchedule
import Proofs.BlsG1Mul.RISCVStandardPlatform
import Proofs.BlsG1Add.RISCVStandardFront

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr BorrowAgreement)
open Crypto.BlsG1Double (coordinates pointValue pointRegion readPoint decode)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure AmbientResult (entry out : CPU) (p : G1 Fp) : Prop where
  returns : ReturnFacts entry out
  status : out.reg 10#5 = 0#64
  platform : out.reg 3#5 = entry.reg 3#5 ∧ out.reg 4#5 = entry.reg 4#5
  value : pointValue out.mem (entry.reg 12#5) =
    coordinates (Crypto.BlsG1Mul.reference (readLimbs entry.mem (entry.reg 11#5)).value p)
  canonical : Crypto.BlsG1Neg.Valid (readPoint out.mem (entry.reg 12#5))
  mathematical : G1.projectiveEq (decode (readPoint out.mem (entry.reg 12#5)))
    (G1.mulNat p (readLimbs entry.mem (entry.reg 11#5)).value) = true
  referenceProjective : G1.projectiveEq (Crypto.BlsG1Mul.reference (readLimbs entry.mem (entry.reg 11#5)).value p)
    (G1.mulNat p (readLimbs entry.mem (entry.reg 11#5)).value) = true
  frame : ∀ addr, (scopeAt entry).protected addr → ¬(entryStack entry).Contains addr →
    ¬(pointRegion (entry.reg 12#5)).Contains addr → out.mem.cells addr = entry.mem.cells addr

theorem transport_result (entry serial out : CPU) (p : G1 Fp) (resources : EntryResources entry)
    (same : BorrowAgreement (scopeAt entry).protected serial out)
    (returns : ReturnFacts entry serial) (status : serial.reg 10#5 = 0#64)
    (platform : serial.reg 3#5 = entry.reg 3#5 ∧ serial.reg 4#5 = entry.reg 4#5)
    (value : pointValue serial.mem (entry.reg 12#5) =
      coordinates (Crypto.BlsG1Mul.reference (readLimbs entry.mem (entry.reg 11#5)).value p))
    (mathematical : G1.projectiveEq (Crypto.BlsG1Mul.reference (readLimbs entry.mem (entry.reg 11#5)).value p)
      (G1.mulNat p (readLimbs entry.mem (entry.reg 11#5)).value) = true)
    (frame : ∀ addr, ¬(entryStack entry).Contains addr →
      ¬(pointRegion (entry.reg 12#5)).Contains addr → serial.mem.cells addr = entry.mem.cells addr) :
    AmbientResult entry out p := by
  have reg (r) : out.reg r = serial.reg r := by simp only [Crypto.RISCV64.CPU.reg, same.registers]
  have vals : pointValue out.mem (entry.reg 12#5) = pointValue serial.mem (entry.reg 12#5) := by
    apply Crypto.BlsG1Add.Standard.RISCV64.point_agrees _ _ _ resources.output.valid
    intro addr hit
    exact (same.memory addr (Or.inr (Or.inl hit))).symm
  have actualValue := vals.trans value
  have decoded := Crypto.BlsG1Mul.decoded_point actualValue
  have actualMath : G1.projectiveEq (decode (readPoint out.mem (entry.reg 12#5)))
      (G1.mulNat p (readLimbs entry.mem (entry.reg 11#5)).value) = true := by
    rw [decoded.2]
    exact mathematical
  refine ⟨⟨same.pc.symm.trans returns.pc, (reg _).trans returns.sp,
    fun i => (reg _).trans (returns.saved i)⟩, (reg _).trans status, ⟨(reg _).trans platform.1, (reg _).trans platform.2⟩,
    actualValue, decoded.1, actualMath, mathematical, ?_⟩
  intro addr held awayStack awayOutput
  exact (same.memory addr held).symm.trans (frame addr awayStack awayOutput)

#print axioms transport_result
end Crypto.BlsG1Mul.Standard.RISCV64
