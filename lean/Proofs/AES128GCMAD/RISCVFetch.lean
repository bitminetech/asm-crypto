import Proofs.AES128GCMAE.RISCVFetch
import Proofs.RISCV64.Generated.SailAES128GCMADDecode

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op decodeChunk validAES)
open Crypto.Keccak256 (CodeLoaded DecodedBytes)
open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem operands_checked : (instructions.all fun chunk => (decodeChunk chunk).any validAES) = true := by
  decide +kernel

theorem fetched_retires {s : CPU} {m : Machine} {base : Addr} {off : Nat} {op : Op}
    (site : DecodedBytes decodeChunk Op.width instructions 0 off op)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base instructions)
    (placement : ChunkCodePlacement instructions base s.mem)
    (memory : OperandMemory s (op.accesses s)) (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ ast next, decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
      aesInstruction (op.width, ast) = some op ∧ stepScalar.run m = .ok (some ast) next ∧
      StateAgrees next (op.step s) ∧ SystemRegistersAgree m next := by
  refine Crypto.AES128GCMAE.RISCV64.fetched_retires_from_certificate site pc code placement memory board view
    ?_ operands_checked
  intro i inside
  apply aes128gcmadDecodeAtStarts m board.decode
  rw [← Option.some.inj aes128gcmadDecodeStartsComplete]
  exact List.mem_range.mpr inside

end Crypto.AES128GCMAD.RISCV64
