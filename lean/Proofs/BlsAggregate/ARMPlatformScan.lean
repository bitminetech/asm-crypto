import Proofs.BlsAggregate.ARMLinked
import Proofs.BlsG2Uncompress.ARMPlatformPath

set_option maxRecDepth 34000
set_option maxHeartbeats 24000000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State Instr)
open Crypto.Poly1305.ARM64 (routineImage decodeAt)
open Crypto.BlsG2Uncompress.ARM64 (keepsPlatform frame_checked fetched_checked Platform)

def Checked (bytes : List (Array UInt8)) (count : Nat) : Prop :=
  (routineImage bytes 0#64).code.length = 4 * count ∧
    ∀ i : Fin count, ((Crypto.Poly1305.ARM64.decodeAt (routineImage bytes) (4 * i.val)).map keepsPlatform).getD true = true

theorem Checked.frame {bytes count} (h : Checked bytes count) (base : Address) (s : State) (op : Instr)
    (found : (routineImage bytes base).fetch s.pc = some op) :
    Platform s (Crypto.ChaCha20.ARM64.execute op s) :=
  frame_checked s op (fetched_checked bytes base _ op count h.1 h.2 found)

theorem main_checked : Checked Crypto.BlsAggregate.Image.arm64Instructions 77 := by
  constructor <;> decide +kernel

theorem add_checked : Checked Crypto.BlsG2Add.arm64Instructions 317 := by
  constructor <;> decide +kernel

theorem double_checked : Checked Crypto.BlsG2Double.arm64Instructions 203 := by
  constructor <;> decide +kernel

theorem compress_checked : Checked Crypto.BlsG2Compress.arm64Instructions 59 := by
  constructor <;> decide +kernel

theorem affine_checked : Checked Crypto.BlsG2Affine.arm64Instructions 65 := by
  constructor <;> decide +kernel

theorem inversePair_checked : Checked Crypto.BlsFp2Inverse.arm64Instructions 37 := by
  constructor <;> decide +kernel

theorem subPair_checked : Checked Crypto.BlsFp2SubStandard.Image.arm64Instructions 16 := by
  constructor <;> decide +kernel

theorem bytes_checked : Checked Crypto.BlsFpToBytes.Standard.arm64Instructions 32 := by
  constructor <;> decide +kernel

theorem negate_checked : Checked Crypto.BlsFpNeg.StandardImage.arm64Instructions 34 := by
  constructor <;> decide +kernel

theorem power_checked : Checked Crypto.BlsFpPow.Standard.arm64Instructions 126 := by
  constructor <;> decide +kernel

theorem inverse_checked : Checked Crypto.BlsFpInverse.Standard.arm64Instructions 20 := by
  constructor <;> decide +kernel

#print axioms Checked.frame
#print axioms main_checked
#print axioms add_checked
#print axioms double_checked
#print axioms compress_checked
#print axioms affine_checked
#print axioms inversePair_checked
#print axioms subPair_checked
#print axioms bytes_checked
#print axioms negate_checked
#print axioms power_checked
#print axioms inverse_checked

end Crypto.BlsAggregate.ARM64
