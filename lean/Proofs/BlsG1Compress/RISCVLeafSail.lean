import Proofs.BlsG1Compress.RISCVLeafMemory
import Proofs.KzgChallenge.RISCVView

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay decodeChunk loaded)
open Crypto.Keccak256 (byteLength)

abbrev PolySailRun {P : Addr → Prop} (mem : Crypto.RISCV64.MemorySchedule P) :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses mem

end Crypto.BlsG1Compress.RISCV64
