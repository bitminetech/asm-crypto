import Proofs.BlsG1Uncompress.ARMInvocation
import Proofs.BlsG2Neg.ARM64Trace

namespace Crypto.BlsG1Uncompress.ARM64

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

abbrev Checked (offset : Nat) (code : List Instr) : Prop := checkStraightLine wrapper offset code = true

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

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem save_area (s : State) : saveArea s = ⟨s.sp - 96#64, 96⟩ := by
  rw [saveArea, frame, stackRegion_slice _ _ _ _ (by decide)]

theorem save_grants {base : Address} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have valid := regionSlice_valid (frame c.cpu) 1344 96 (frame_valid c) (by change 1344 + 96 ≤ 1440; decide)
  have inside := regionSlice_inside (frame c.cpu) 1344 96 (frame_valid c) (by change 1344 + 96 ≤ 1440; decide)
  have grant := caller_region_write c.cpu.mem (saveArea c.cpu) valid
    (fun p held => c.writeFrame p (inside p held)) (8 * i.val) 8 (by
      change 8 * i.val + 8 ≤ 96
      have fit := i.isLt
      omega)
  rw [save_area] at grant
  exact grant

theorem saved_exterior {base : Address} (c : Invocation base) (p : Address)
    (away : ¬(frame c.cpu).Contains p) : (frameMem c.cpu 96#64).cells p = c.cpu.mem.cells p := by
  have valid := regionSlice_valid (frame c.cpu) 1344 96 (frame_valid c) (by change 1344 + 96 ≤ 1440; decide)
  have inside := regionSlice_inside (frame c.cpu) 1344 96 (frame_valid c) (by change 1344 + 96 ≤ 1440; decide)
  have distance := caller_outside_delta (saveArea c.cpu) valid p (fun held => away (inside p held))
  rw [save_area] at distance
  exact writeWords_outside _ _ _ 12 p distance

end Crypto.BlsG1Uncompress.ARM64
