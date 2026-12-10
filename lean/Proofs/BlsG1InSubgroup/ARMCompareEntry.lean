import Proofs.BlsG1InSubgroup.ARMStateFlow

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Double (decode readPoint)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.ARM64 (boolWord)
open EthLib.Cryptography.Bls (G1)

theorem prepare_comparison {base : Word} {initial s prod ready : State} {scalarEvents probeEvents}
    (entry : InitialResources base initial) (start : FieldPlanContext base initial s)
    (startReturn : ProtectedReturn base initial s)
    (beta : fieldValue s.mem (betaLiteral base).base = BlsFp6Mul.fromFp G1.beta)
    (startFlag : s.readReg64 .x21 = boolWord (inputPoint initial).isInfinity)
    (scalarRun : LinkedExecution (wrapperImageAt base) s scalarEvents prod)
    (multiplication : ScalarPairResult base initial s prod)
    (probeRun : LinkedExecution (wrapperImageAt base) prod probeEvents ready)
    (probe : ProbeResult base .product prod ready)
    (write : s.mem.canWrite (s.readReg64 .x20) 8 = true) :
    let q := decode (readPoint prod.mem prod.sp)
    ComparisonEntry base initial ready (inputPoint initial) q ∧
      ProtectedReturn base initial ready ∧
      comparison (inputPoint initial) q = G1.inSubgroup (inputPoint initial) := by
  let q := decode (readPoint prod.mem prod.sp)
  have context := start.keep scalarRun multiplication.sp multiplication.src multiplication.frame
  have protection := startReturn.keep scalarRun multiplication.sp multiplication.dst multiplication.frame
  have tested := context.readonly probeRun probe.effect.mem probe.effect.sp probe.input
  have testedReturn := protection.keep probeRun probe.effect.sp probe.output (fun a _ =>
    congrArg (fun m : Arm64.Memory => m.cells a) probe.effect.mem)
  have pBefore := input_read_only start.memory start.source startReturn.frame
  have pSame := input_read_only tested.memory tested.source testedReturn.frame
  have valid : BlsG1Neg.Valid (readPoint ready.mem (ready.readReg64 .x19)) := pSame.symm ▸ entry.canonical
  have pValue := operand_point_values valid
  have qValue := operand_point_values multiplication.canonical
  have sameZ : ((readWords prod.mem (Probe.product.address prod)).value == 0) = q.isInfinity :=
    point_infinity_bit multiplication.canonical
  have qFlag : ready.readReg64 .x22 = boolWord (!q.isInfinity) := by
    have flag : ready.readReg64 .x22 = boolWord (!((readWords prod.mem (Probe.product.address prod)).value == 0)) :=
      probe.flag
    rw [flag, sameZ]
  have readyWrite : ready.mem.canWrite (ready.readReg64 .x20) 8 = true := by
    rw [probe.output, multiplication.dst, path_write probeRun, path_write scalarRun]
    exact write
  have readyBeta : fieldValue ready.mem (betaLiteral base).base = BlsFp6Mul.fromFp G1.beta := by
    rw [probe.effect.mem]; exact beta_after start beta multiplication.frame
  have readyInput : BlsG1Double.pointValue ready.mem (ready.readReg64 .x19) = BlsG1Double.coordinates (inputPoint initial) :=
    pValue.trans (congrArg (BlsG1Double.coordinates ∘ decode) pSame)
  have readyProduct : BlsG1Double.pointValue ready.mem ready.sp = BlsG1Double.coordinates q := by
    rw [probe.effect.mem, probe.effect.sp]
    exact qValue
  refine ⟨⟨tested, initial_values readyInput readyProduct readyBeta, probe.pc, probe.live, readyWrite,
    (probe.infinity rfl).trans (multiplication.infinity.trans startFlag), qFlag⟩, testedReturn, ?_⟩
  have compare := multiplication.result
  rw [pBefore] at compare
  exact compare

end Crypto.BlsG1InSubgroup.ARM64
