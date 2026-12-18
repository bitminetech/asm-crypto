import Models.BlsHashToG2PointImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.BlsHashToG2Point.ARM64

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
    (arm64CallOffsets.zip [
      arm64XmdDelta, arm64FieldDelta, arm64FieldDelta, arm64FieldDelta,
      arm64FieldDelta, arm64SwuDelta, arm64SwuDelta, arm64IsoDelta,
      arm64IsoDelta, arm64AddDelta, arm64ClearDelta]).map (fun (pc,delta) => (pc, .bl (BitVec.ofInt 64 (delta - pc)))) := by
  decide +kernel

#print axioms exact_code
#print axioms linked_calls

end Crypto.BlsHashToG2Point.ARM64
