import Proofs.BlsSimpleSwu.ARMLinked
import Proofs.BlsG2Uncompress.ARMMulPlatform
import Proofs.BlsFp2Sqrt.ARMABI

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (instructionObservation InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.Poly1305.ARM64 (routineImage decodeAt)
open Crypto.BlsG2Uncompress.ARM64 (Platform keepsPlatform frame_checked fetched_checked
  square_certificate sub_certificate addition_certificate product_certificate add_certificate
  canonical_certificate neg_certificate)

theorem swu_certificate :
    (routineImage arm64Instructions 0#64).code.length = 4 * 171 ∧
      ∀ i : Fin 171, ((decodeAt (routineImage arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

theorem curve_certificate :
    (routineImage BlsSwuG.arm64Instructions 0#64).code.length = 4 * 40 ∧
      ∀ i : Fin 40, ((decodeAt (routineImage BlsSwuG.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

theorem inverse_certificate :
    (routineImage BlsFp2Inverse.arm64Instructions 0#64).code.length = 4 * 37 ∧
      ∀ i : Fin 37, ((decodeAt (routineImage BlsFp2Inverse.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

theorem fpInv_certificate :
    (routineImage BlsFpInverse.Standard.arm64Instructions 0#64).code.length = 4 * 20 ∧
      ∀ i : Fin 20, ((decodeAt (routineImage BlsFpInverse.Standard.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

theorem fpPow_certificate :
    (routineImage BlsFpPow.Standard.arm64Instructions 0#64).code.length = 4 * 126 ∧
      ∀ i : Fin 126, ((decodeAt (routineImage BlsFpPow.Standard.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

theorem fpNeg_certificate :
    (routineImage BlsFpNeg.StandardImage.arm64Instructions 0#64).code.length = 4 * 34 ∧
      ∀ i : Fin 34, ((decodeAt (routineImage BlsFpNeg.StandardImage.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

theorem fpAdd_certificate :
    (routineImage BlsFpAdd.arm64Instructions 0#64).code.length = 4 * 34 ∧
      ∀ i : Fin 34, ((decodeAt (routineImage BlsFpAdd.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

theorem parity_certificate :
    (routineImage BlsFp2Sgn0.arm64Instructions 0#64).code.length = 4 * 43 ∧
      ∀ i : Fin 43, ((decodeAt (routineImage BlsFp2Sgn0.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel


theorem mul_platform (addr : Address) (s : State) (op : Instr)
    (seen : (BlsFp2MulStandard.ARM64.image addr).fetch s.pc = some op) :
    Platform s (Crypto.ChaCha20.ARM64.execute op s) := by
  let x := addr - BitVec.ofInt 64 BlsG2Uncompress.arm64MulDelta
  apply Crypto.BlsG2Uncompress.ARM64.mul_frame x s op
  change (BlsFp2MulStandard.ARM64.image (x + BitVec.ofInt 64 BlsG2Uncompress.arm64MulDelta)).fetch s.pc = _
  rw [show x + BitVec.ofInt 64 BlsG2Uncompress.arm64MulDelta = addr from BitVec.sub_add_cancel _ _]
  exact seen

theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) s events t) : Platform s t := by
  induction walk with
  | nil => exact RegisterFrame.refl _ _
  | @step state _ op routine trace allowed running declared loaded rest later =>
    apply RegisterFrame.trans _ later
    cases routine with
    | sqrt part =>
      have step : LinkedExecution (BlsFp2Sqrt.ARM64.imageAt (sqrtAt base)) state
          [instructionObservation op state] (Crypto.ChaCha20.ARM64.execute op state) :=
        .step (routine := part) allowed running declared loaded (.nil _ rest.first_running)
      exact BlsFp2Sqrt.ARM64.path_platform step
    | wrapper => exact frame_checked _ _ (fetched_checked arm64Instructions
          _ state.pc op 171 swu_certificate.1 swu_certificate.2 declared)
    | scalar => exact frame_checked _ _ (fetched_checked BlsFpAdd.arm64Instructions
          _ state.pc op 34 fpAdd_certificate.1 fpAdd_certificate.2 declared)
    | inverse i =>
      cases i with
      | wrapper => exact frame_checked _ _ (fetched_checked BlsFp2Inverse.arm64Instructions
          _ state.pc op 37 inverse_certificate.1 inverse_certificate.2 declared)
      | inverse => exact frame_checked _ _ (fetched_checked BlsFpInverse.Standard.arm64Instructions
          _ state.pc op 20 fpInv_certificate.1 fpInv_certificate.2 declared)
      | power => exact frame_checked _ _ (fetched_checked BlsFpPow.Standard.arm64Instructions
          _ state.pc op 126 fpPow_certificate.1 fpPow_certificate.2 declared)
      | negate => exact frame_checked _ _ (fetched_checked BlsFpNeg.StandardImage.arm64Instructions
          _ state.pc op 34 fpNeg_certificate.1 fpNeg_certificate.2 declared)
      | multiply => exact frame_checked _ _ (fetched_checked BlsFpMul.Standard.arm64Instructions
          _ state.pc op 456 product_certificate.1 product_certificate.2 declared)
      | add => exact frame_checked _ _ (fetched_checked BlsFpAdd.StandardImage.arm64Instructions
          _ state.pc op 39 addition_certificate.1 addition_certificate.2 declared)
    | curve i =>
      cases i with
      | wrapper => exact frame_checked _ _ (fetched_checked BlsSwuG.arm64Instructions
          _ state.pc op 40 curve_certificate.1 curve_certificate.2 declared)
      | multiply => exact mul_platform _ state op declared
      | add part =>
        cases part with
        | wrapper => exact frame_checked _ _ (fetched_checked BlsFp2AddStandard.Image.arm64Instructions
            _ state.pc op 16 add_certificate.1 add_certificate.2 declared)
        | scalar => exact frame_checked _ _ (fetched_checked BlsFpAdd.StandardImage.arm64Instructions
            _ state.pc op 39 addition_certificate.1 addition_certificate.2 declared)
    | square i =>
      cases i with
      | wrapper => exact frame_checked _ _ (fetched_checked BlsFp2SquareStandard.Image.arm64Instructions
          (squareAt base) state.pc op 38 square_certificate.1 square_certificate.2 declared)
      | subtract => exact frame_checked _ _ (fetched_checked BlsFpSub.StandardImage.arm64Instructions
          _ state.pc op 38 sub_certificate.1 sub_certificate.2 declared)
      | addition => exact frame_checked _ _ (fetched_checked BlsFpAdd.StandardImage.arm64Instructions
          _ state.pc op 39 addition_certificate.1 addition_certificate.2 declared)
      | multiply => exact frame_checked _ _ (fetched_checked BlsFpMul.Standard.arm64Instructions
          _ state.pc op 456 product_certificate.1 product_certificate.2 declared)
    | multiply => exact mul_platform (mulAt base) state op declared
    | add i =>
      cases i with
      | wrapper => exact frame_checked _ _ (fetched_checked BlsFp2AddStandard.Image.arm64Instructions
          (addAt base) state.pc op 16 add_certificate.1 add_certificate.2 declared)
      | scalar => exact frame_checked _ _ (fetched_checked BlsFpAdd.StandardImage.arm64Instructions
          _ state.pc op 39 addition_certificate.1 addition_certificate.2 declared)
    | sign i =>
      cases i with
      | wrapper => exact frame_checked _ _ (fetched_checked BlsFp2Sgn0.arm64Instructions
          _ state.pc op 43 parity_certificate.1 parity_certificate.2 declared)
      | canonical part =>
        cases part with
        | canonical => exact frame_checked _ _ (fetched_checked BlsFpCanonical.Standard.arm64Instructions
            _ state.pc op 23 canonical_certificate.1 canonical_certificate.2 declared)
        | multiply => exact frame_checked _ _ (fetched_checked BlsFpMul.Standard.arm64Instructions
            _ state.pc op 456 product_certificate.1 product_certificate.2 declared)
    | negate => exact frame_checked _ _ (fetched_checked BlsFp2NegStandard.arm64Instructions
        (negAt base) state.pc op 60 neg_certificate.1 neg_certificate.2 declared)

#print axioms swu_certificate
#print axioms curve_certificate
#print axioms inverse_certificate
#print axioms fpInv_certificate
#print axioms fpPow_certificate
#print axioms fpNeg_certificate
#print axioms fpAdd_certificate
#print axioms parity_certificate
#print axioms mul_platform
#print axioms path_platform

end Crypto.BlsSimpleSwu.ARM64
