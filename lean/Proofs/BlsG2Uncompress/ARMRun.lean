import Proofs.BlsG2Uncompress.ARMReplay
import Proofs.BlsG2Uncompress.ARMInvocation
import Proofs.BlsG2Neg.ARM64Trace

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State Instr ExecStatus)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation instructionObservation loaded_fetch_of_fetch
  runDecoded address_delta caller_region_write caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem writeWords_outside writeWords_canRead)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine decodeAt fragment_replay checkStraightLine_permitted routineImage run_append)

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem save_area (s : State) : saveArea s = ⟨s.sp - 96#64, 96⟩ := by
  rw [saveArea, frame, stackRegion_slice _ _ _ _ (by decide)]

theorem save_grants {base : Address} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have valid := regionSlice_valid (frame c.cpu) 1728 96 (frame_valid c) (by change 1728 + 96 ≤ 1824; decide)
  have inside := regionSlice_inside (frame c.cpu) 1728 96 (frame_valid c) (by change 1728 + 96 ≤ 1824; decide)
  have grant := caller_region_write c.cpu.mem (saveArea c.cpu) valid
    (fun p held => c.writeFrame p (inside p held)) (8 * i.val) 8 (by
      change 8 * i.val + 8 ≤ 96
      have fit := i.isLt
      omega)
  rw [save_area] at grant
  exact grant

theorem saved_exterior {base : Address} (c : Invocation base) (p : Address)
    (away : ¬(frame c.cpu).Contains p) : (frameMem c.cpu 96#64).cells p = c.cpu.mem.cells p := by
  have valid := regionSlice_valid (frame c.cpu) 1728 96 (frame_valid c) (by change 1728 + 96 ≤ 1824; decide)
  have inside := regionSlice_inside (frame c.cpu) 1728 96 (frame_valid c) (by change 1728 + 96 ≤ 1824; decide)
  have distance := caller_outside_delta (saveArea c.cpu) valid p (fun held => away (inside p held))
  rw [save_area] at distance
  exact writeWords_outside _ _ _ 12 p distance

#print axioms frame_valid
#print axioms save_area
#print axioms save_grants
#print axioms saved_exterior

end Crypto.BlsG2Uncompress.ARM64
