import Proofs.SHA512Block.SailSHA512ScheduleStartDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512ScheduleStartStarts : List Nat := sha512schedulestartDecodeStarts0

theorem sha512schedulestartDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.scheduleStartImage.length) = some checkedSHA512ScheduleStartStarts := by
  decide +kernel

theorem sha512schedulestartDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512ScheduleStartStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.scheduleStartImage) s off := by
  exact sha512schedulestartDecodePart0 s profile off h

#print axioms sha512schedulestartDecodeStartsComplete
#print axioms sha512schedulestartDecodeAtStarts

end Crypto.RISCV64.SailPort
