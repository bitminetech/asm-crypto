import Proofs.RISCV64.Generated.SailHMACSHA256FinishDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedHMACSHA256FinishStarts : List Nat := hmacsha256finishDecodeStarts0

theorem hmacsha256finishDecodeStartsComplete : (instructionStarts (fun idx => Crypto.HMACSHA256.RISCV64.finish.image[idx]!.toBitVec) Crypto.HMACSHA256.RISCV64.finish.image.size 0 (Crypto.HMACSHA256.RISCV64.finish.image.size / 2)) = some checkedHMACSHA256FinishStarts := by
  decide +kernel

theorem hmacsha256finishDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedHMACSHA256FinishStarts) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s off := by
  exact hmacsha256finishDecodePart0 s profile off h

#print axioms hmacsha256finishDecodeStartsComplete
#print axioms hmacsha256finishDecodeAtStarts

end Crypto.RISCV64.SailPort
