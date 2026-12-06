import Proofs.SHA512Block.SailSHA512ScheduleIterationDecode.Part0
import Proofs.SHA512Block.SailSHA512ScheduleIterationDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512ScheduleIterationStarts : List Nat := sha512scheduleiterationDecodeStarts0 ++ (sha512scheduleiterationDecodeStarts1)

theorem sha512scheduleiterationDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.scheduleIterationImage.length) = some checkedSHA512ScheduleIterationStarts := by
  decide +kernel

theorem sha512scheduleiterationDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512ScheduleIterationStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.scheduleIterationImage) s off := by
  simp only [checkedSHA512ScheduleIterationStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact sha512scheduleiterationDecodePart0 s profile off h0
  · exact sha512scheduleiterationDecodePart1 s profile off h1

#print axioms sha512scheduleiterationDecodeStartsComplete
#print axioms sha512scheduleiterationDecodeAtStarts

end Crypto.RISCV64.SailPort
