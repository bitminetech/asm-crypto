import Proofs.BlsFp2Mul.ARMFrame
import Proofs.BlsFp2Mul.ARMControl
import Proofs.BlsFp2Mul.ARMTerms
import Proofs.BlsFp2Mul.ARMMaskedAdd

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305.ARM64 (localInstruction sequential)

def crossTerm : List Arm64.Instr :=
  (((leftSum ++ rightSum) ++ crossRight) ++ productCode) ++ stackStoreWide 192

def prepare : List Arm64.Instr :=
  ((enterFrame ++ firstTerm) ++ secondTerm) ++ crossTerm

def imaginaryProgram : List Arm64.Instr :=
  ((stackLoadWide 192 ++ stackSubtractWide 0) ++ stackSubtractWide 96) ++
    (redcCode ++ (subtractModulus ++ selectReduced))

def realProgram : List Arm64.Instr :=
  (((stackLoadWide 0 ++ stackSubtractWide 96) ++ maskSquared) ++ addMaskedSquared) ++
    (redcCode ++ (subtractModulus ++ selectReduced))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 38000000 in
theorem exact_program :
    code = (((((prepare ++ loadModulus) ++ imaginaryProgram) ++ storeReduced 48) ++ realProgram) ++
      storeReduced 0) ++ exitFrame := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem prepare_linear :
    prepare.all localInstruction = true ∧ prepare.all sequential = true ∧ prepare.length = 509 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem middle_linear :
    let middle := (loadModulus ++ imaginaryProgram) ++ storeReduced 48
    middle.all localInstruction = true ∧ middle.all sequential = true ∧ middle.length = 325 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem real_prefix_linear :
    let initial := stackLoadWide 0 ++ stackSubtractWide 96
    initial.all localInstruction = true ∧ initial.all sequential = true ∧ initial.length = 24 := by
  decide +kernel

end Crypto.BlsFp2Mul.ARM64
