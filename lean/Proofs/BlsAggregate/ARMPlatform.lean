import Proofs.BlsAggregate.ARMPlatformScan

set_option maxRecDepth 28000
set_option maxHeartbeats 4500000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State Instr)
open Crypto.BlsG2Uncompress.ARM64 (Platform)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

private theorem multiply_frame (base : Address) (s : State) (op : Instr)
    (found : (Crypto.BlsFp2MulStandard.ARM64.image base).fetch s.pc = some op) :
    Platform s (execute op s) := by
  let d := BitVec.ofInt 64 Crypto.BlsG2Uncompress.arm64MulDelta
  apply BlsG2Uncompress.ARM64.mul_frame (base - d) s op
  change (Crypto.BlsFp2MulStandard.ARM64.image (base - d + d)).fetch s.pc = some op
  rw [BitVec.sub_add_cancel]
  exact found

private theorem productScan : Checked Crypto.BlsFpMul.Standard.arm64Instructions 456 :=
  BlsG2Uncompress.ARM64.product_certificate

private theorem additionScan : Checked Crypto.BlsFpAdd.StandardImage.arm64Instructions 39 :=
  BlsG2Uncompress.ARM64.addition_certificate

private theorem signScan : Checked Crypto.BlsFpSignBit.Standard.arm64Instructions 41 :=
  BlsG2Uncompress.ARM64.sign_certificate

private theorem canonicalScan : Checked Crypto.BlsFpCanonical.Standard.arm64Instructions 23 :=
  BlsG2Uncompress.ARM64.canonical_certificate

private theorem squareScan : Checked Crypto.BlsFp2SquareStandard.Image.arm64Instructions 38 :=
  BlsG2Uncompress.ARM64.square_certificate

private theorem subScan : Checked Crypto.BlsFpSub.StandardImage.arm64Instructions 38 :=
  BlsG2Uncompress.ARM64.sub_certificate

private theorem addScan : Checked Crypto.BlsFp2AddStandard.Image.arm64Instructions 16 :=
  BlsG2Uncompress.ARM64.add_certificate

private theorem signPairScan : Checked Crypto.BlsFp2SignBit.arm64Instructions 42 :=
  BlsG2Uncompress.ARM64.signPair_certificate

theorem addition_platform (base : Address) (i : BlsG2Add.ARM64.Image) (s : State) (op : Instr)
    (found : (i.program base).fetch s.pc = some op) : Platform s (execute op s) := by
  cases i with
  | wrapper => exact add_checked.frame base s op found
  | child part =>
    cases part with
    | wrapper => exact double_checked.frame _ s op found
    | add => exact addScan.frame _ s op found
    | sub => exact subPair_checked.frame _ s op found
    | square => exact squareScan.frame _ s op found
    | mul => exact multiply_frame _ s op found
    | squareAdd => exact additionScan.frame _ s op found
    | squareSub => exact subScan.frame _ s op found
    | squareMul => exact productScan.frame _ s op found

theorem affine_platform (base : Address) (i : BlsG2Affine.ARM64.Image) (s : State) (op : Instr)
    (found : (BlsG2Affine.ARM64.imageAt base i).fetch s.pc = some op) : Platform s (execute op s) := by
  cases i with
  | wrapper => exact affine_checked.frame base s op found
  | multiply => exact multiply_frame _ s op found
  | square part =>
    cases part with
    | wrapper => exact squareScan.frame _ s op found
    | addition => exact additionScan.frame _ s op found
    | subtract => exact subScan.frame _ s op found
    | multiply => exact productScan.frame _ s op found
  | inverse part =>
    cases part with
    | wrapper => exact inversePair_checked.frame _ s op found
    | multiply => exact productScan.frame _ s op found
    | add => exact additionScan.frame _ s op found
    | inverse => exact inverse_checked.frame _ s op found
    | power => exact power_checked.frame _ s op found
    | negate => exact negate_checked.frame _ s op found

theorem compression_platform (base : Address) (i : BlsG2Compress.ARM64.Image) (s : State) (op : Instr)
    (found : (BlsG2Compress.ARM64.imageAt base i).fetch s.pc = some op) : Platform s (execute op s) := by
  cases i with
  | wrapper => exact compress_checked.frame base s op found
  | affine part => exact affine_platform _ part s op found
  | toBytes part =>
    cases part with
    | wrapper => exact bytes_checked.frame _ s op found
    | canonical => exact canonicalScan.frame _ s op found
    | multiply => exact productScan.frame _ s op found
  | signBit part =>
    cases part with
    | wrapper => exact signPairScan.frame _ s op found
    | sign j =>
      cases j with
      | wrapper => exact signScan.frame _ s op found
      | canonical => exact canonicalScan.frame _ s op found
      | multiply => exact productScan.frame _ s op found

theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) : Platform s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step s _ op image _ allowed live atPC fetched tail ih =>
    apply RegisterFrame.trans _ ih
    cases image with
    | main => exact main_checked.frame base s op atPC
    | parse part =>
      exact BlsG2Uncompress.ARM64.path_platform (base := parseBase base)
        (.step (routine := part) allowed live atPC fetched (.nil _ tail.first_running))
    | add part => exact addition_platform (addBase base) part s op atPC
    | compress part => exact compression_platform (compressBase base) part s op atPC

#print axioms addition_platform
#print axioms affine_platform
#print axioms compression_platform
#print axioms path_platform

end Crypto.BlsAggregate.ARM64
