import Models.RISCV64SailDecodeAES
import Proofs.RISCV64.SailOperandProof
import Proofs.RISCV64.SailChunkFetch
import Proofs.AES128CTR.RISCV64Linked

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64.SailPort

def validAES : Op → Bool
  | .core op => validPoly op
  | .branchNonnegative _ v => v.toNat % 2 == 0
  | _ => true

private def checkChunk (c : Array UInt8) : Bool :=
  (c.size == (if ((c[1]!.toBitVec).append c[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2)) &&
    (decodeChunk c).any validAES

set_option maxRecDepth 262144 in
set_option maxHeartbeats 40000000 in
private theorem ctr_chunks_valid (r : CtrRoutine) : r.bytes.all checkChunk = true := by
  cases r <;> decide +kernel

theorem ctr_chunks_packed (r : CtrRoutine) (c : Array UInt8) (h : c ∈ r.bytes) : ChunkPacked c :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (ctr_chunks_valid r) c h)).1

theorem ctr_site_valid {r : CtrRoutine} {c : Array UInt8} {op : Op} (member : c ∈ r.bytes)
    (decoded : decodeChunk c = some op) : validAES op = true := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (ctr_chunks_valid r) c member)).2
  simpa [decoded] using h

end Crypto.AES128CTR.RISCV64
