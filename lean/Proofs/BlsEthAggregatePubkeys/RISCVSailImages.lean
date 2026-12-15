import Proofs.BlsEthAggregatePubkeys.RISCVGate
import Proofs.BlsEthAggregatePubkeys.RISCVLinked
import Proofs.BlsKeyValidate.RISCVSchedule
import Proofs.BlsKeyValidate.RISCVStatic
import Proofs.BlsKeyValidatePoint.RISCVSerial
import Proofs.BlsG1AddAffine.RISCVAmbient
namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction)
open Crypto.BlsG1Mul.Standard.RISCV64 (caller_of_aes combinedValid)
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
theorem child_valid (s : Crypto.RISCV64.CPU) (r : Part) :
    ((imagesAt s).bytes r).all
      (fun chunk => ((imagesAt s).decoder r chunk).any combinedValid) = true := by
  cases r with
  | main => dsimp only [imagesAt];decide +kernel

theorem image_decode (entry : Crypto.RISCV64.CPU) (m : Machine) (r : Part)
    (profile : DecodeProfile m) (i : Nat) (inside : i < ((imagesAt entry).bytes r).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt entry).decoder r) ((imagesAt entry).bytes r) m i := by
  cases r with
  | main =>
    apply blsethaggregatepubkeysDecodeAtStarts m profile
    have eq := Option.some.inj blsethaggregatepubkeysDecodeStartsComplete
    rw [← eq]
    exact List.mem_range.mpr inside

theorem image_admissible (entry : Crypto.RISCV64.CPU) (r : Part) {chunk : Array UInt8} {op : Op}
    (member : chunk ∈ (imagesAt entry).bytes r) (parsed : (imagesAt entry).decoder r chunk = some op) :
    combinedValid op = true := by
  have all := child_valid entry r
  simpa [parsed] using List.all_eq_true.mp all chunk member

end Crypto.BlsEthAggregatePubkeys.RISCV64
