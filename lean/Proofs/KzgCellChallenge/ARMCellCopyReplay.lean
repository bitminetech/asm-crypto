import Proofs.KzgCellChallenge.ARMCommitReplay
import Proofs.KzgCellChallenge.ARMCellLoop
import Proofs.KzgChallenge.ARMFragments

set_option maxHeartbeats 3000000
namespace Crypto.Kzg.CellChallenge.ARM64

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Kzg.Challenge.ARM64 (replay_observes)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay routineImage checkStraightLine_permitted)

theorem pair_checked (image : Image) :
    checkStraightLine (routineImage (chunks image)) 232 cellPair = true := by
  cases image <;> decide +kernel

theorem pair_replay {image : Image} {base : Word} {s : State} (pc : s.pc = base + 232#64)
    (loaded : (text image base .wrapper).CodeLoaded s.mem)
    (awake : (runDecoded cellPair s).status = .Running) :
    ∃ events, LinkedExecution (text image base) s events (runDecoded cellPair s) ∧
      (text image base .wrapper).CodeLoaded (runDecoded cellPair s).mem ∧ events = decodedEvents cellPair s := by
  have code : (routineImage (chunks image) base).CodeLoaded s.mem := by
    rw [chunk_code]; exact loaded
  have checked := pair_checked image
  obtain ⟨events, replay⟩ := fragment_replay checked pc code awake
  rw [chunk_code] at replay
  have permitted := checkStraightLine_permitted checked
  exact ⟨events, replay_linked (routine := Routine.wrapper) replay permitted, replay.keeps_code permitted loaded, replay_observes replay⟩

def payloadEvents (s : State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => payloadEvents s n ++ decodedEvents cellPair (copyBlocks s n)

theorem payload_replay {image : Image} {base : Word} {s : State} (pc : s.pc = base + 232#64)
    (loaded : (text image base .wrapper).CodeLoaded s.mem) (awake : s.status = .Running)
    (count : s.readReg64 .x12 = 128#64) (rights : CellCopyGrants s 128)
    (passes : Nat) (within : passes ≤ 128) :
    ∃ events, LinkedExecution (text image base) s events (copyBlocks s passes) ∧
      (text image base .wrapper).CodeLoaded (copyBlocks s passes).mem ∧ events = payloadEvents s passes := by
  induction passes with
  | zero => exact ⟨[], .nil s awake, loaded, rfl⟩
  | succ n ih =>
    obtain ⟨events, front, code, countEvents⟩ := ih (by omega)
    have previous := cell_copy_prefix s 128 n (by decide) (by decide) (by omega) count rights
    have next := cell_copy_prefix s 128 (n + 1) (by decide) (by decide) within count rights
    have here : (copyBlocks s n).pc = base + 232#64 := by
      rw [previous.pc, if_neg (by omega : n ≠ 128)]
      change s.pc + 0#64 = _
      simpa only [BitVec.add_zero] using pc
    have live : (runDecoded cellPair (copyBlocks s n)).status = .Running := next.live.trans awake
    obtain ⟨tail, last, still, lastEvents⟩ := pair_replay here code live
    exact ⟨events ++ tail, front.append last, still, by rw [countEvents, lastEvents]; rfl⟩

end Crypto.Kzg.CellChallenge.ARM64
