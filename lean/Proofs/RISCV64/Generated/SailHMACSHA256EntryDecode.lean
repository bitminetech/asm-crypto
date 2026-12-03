import Proofs.RISCV64.Generated.SailHMACSHA256EntryDecode.Part0
import Proofs.RISCV64.Generated.SailHMACSHA256EntryDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedHMACSHA256EntryStarts : List Nat := hmacsha256entryDecodeStarts0 ++ (hmacsha256entryDecodeStarts1)

theorem hmacsha256entryDecodeStartsComplete : (instructionStarts (fun idx => Crypto.HMACSHA256.RISCV64.entry.image[idx]!.toBitVec) Crypto.HMACSHA256.RISCV64.entry.image.size 0 (Crypto.HMACSHA256.RISCV64.entry.image.size / 2)) = some checkedHMACSHA256EntryStarts := by
  decide +kernel

theorem hmacsha256entryDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedHMACSHA256EntryStarts) : (HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s off := by
  simp only [checkedHMACSHA256EntryStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact hmacsha256entryDecodePart0 s profile off h0
  · exact hmacsha256entryDecodePart1 s profile off h1

#print axioms hmacsha256entryDecodeStartsComplete
#print axioms hmacsha256entryDecodeAtStarts

end Crypto.RISCV64.SailPort
