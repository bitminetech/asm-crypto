import Models.BlsFastAggregateVerifyCachedImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsFastAggregateVerifyCached.Image

open Arm64
open Crypto.Keccak256.ARM64 (decodeChunk)

def code : List Instr := arm64Instructions.filterMap decodeChunk

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3200000 in
theorem exact_code : arm64Instructions.mapM decodeChunk = some code := by
  decide +kernel

def slice (start stop : Nat) : List Instr :=
  (code.drop (start / 4)).take ((stop - start) / 4)


private def indexedCalls : List (Nat × Instr) :=
  code.zipIdx.filterMap fun (inst, index) => match inst with
  | .bl _ => some (4 * index, inst)
  | _ => none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
theorem linked_calls : indexedCalls =
    (arm64Calls.zip [arm64ValidateDelta,arm64AddDelta,arm64CoreDelta]).map (fun (pc,delta) => (pc, .bl (BitVec.ofInt 64 (delta - pc)))) := by
  decide +kernel

#print axioms exact_code
#print axioms linked_calls

end Crypto.BlsFastAggregateVerifyCached.ARM64
