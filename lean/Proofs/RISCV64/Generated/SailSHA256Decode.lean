import Proofs.RISCV64.Generated.SailSHA256Decode.Part0
import Proofs.RISCV64.Generated.SailSHA256Decode.Part1
import Proofs.RISCV64.Generated.SailSHA256Decode.Part2
import Proofs.RISCV64.Generated.SailSHA256Decode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA256Starts : List Nat := sha256DecodeStarts0 ++ (sha256DecodeStarts1 ++ (sha256DecodeStarts2 ++ (sha256DecodeStarts3)))

theorem sha256DecodeStartsComplete : shaInstructionStarts = some checkedSHA256Starts := by
  decide +kernel

theorem sha256DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA256Starts) : SHAImageDecodeAt s off := by
  simp only [checkedSHA256Starts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact sha256DecodePart0 s profile off h0
  · exact sha256DecodePart1 s profile off h1
  · exact sha256DecodePart2 s profile off h2
  · exact sha256DecodePart3 s profile off h3

#print axioms sha256DecodeStartsComplete
#print axioms sha256DecodeAtStarts

theorem sha256DecodeAgreesAtStarts (off : Nat) (h : off ∈ checkedSHA256Starts) :
    decodeSHAImage off = decodeAt off :=
  SHAImageDecodeAt.agrees off (sha256DecodeAtStarts decodeState decodeState_profile off h)

#print axioms sha256DecodeAgreesAtStarts

end Crypto.RISCV64.SailPort
