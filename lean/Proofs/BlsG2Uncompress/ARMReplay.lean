import Proofs.BlsG2Uncompress.ARMDispatch
import Proofs.BlsG2Uncompress.ARMCheckedFragments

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

private def wrapper := routineImage arm64Instructions

theorem wrapper_segment {base : Address} {s : State} {offset : Nat} {code : List Instr}
    (checked : Checked offset code) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : (runDecoded code s).status = .Running) :
    ∃ events, Replay (imageAt base .wrapper) s code events (runDecoded code s) ∧
      LinkedExecution (imageAt base) s events (runDecoded code s) := by
  obtain ⟨events, schedule⟩ := fragment_replay checked pc loaded live
  exact ⟨events, schedule, replay_linked (routine := Image.wrapper) schedule (checkStraightLine_permitted checked)⟩

theorem wrapper_step {base : Address} {s : State} {offset : Nat} {op : Instr}
    (allowed : Operation op) (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (decoded : decodeAt wrapper offset = some op) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have relative : (s.pc - base).toNat = offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (imageAt base .wrapper).fetch s.pc = some op := by
    change ((wrapper base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [relative]
    exact decoded
  exact .step (routine := Image.wrapper) allowed live declared
    (loaded_fetch_of_fetch loaded declared) (.nil _ next)

#print axioms wrapper_segment
#print axioms wrapper_step

end Crypto.BlsG2Uncompress.ARM64
