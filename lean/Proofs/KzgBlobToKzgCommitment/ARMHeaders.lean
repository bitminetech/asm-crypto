import Proofs.KzgBlobToKzgCommitment.Headers
import Proofs.KzgBlobToKzgCommitment.ARMArguments

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.BlobToKzgCommitment.ARM64
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Arm64 (State)

theorem header_eq {b : Buffers} (u : State)
    (poly : u.readReg64 .x23 = b.poly.base) :
    headerMem u = writeHeaders b u.mem := by
  simp only [headerMem,writeHeaders,poly,Buffers.poly,Buffers.scratch,Buffers.length,Buffers.arena,
    regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.BlobToKzgCommitment.ARM64
