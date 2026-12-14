import Proofs.HKDFSHA256.ARM64ExpandProfileKey
import Proofs.HKDFSHA256.ARM64ExpandProfileBlock
import Proofs.HKDFSHA256.ARM64ExpandExecution

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.Reference
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256.ARM64 (Addr frameReturnEvents routineAddress GrantsPreserved)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem ProfileExpandCaller.execution {fast os base b prk info length authority}
    (start : State) (c : ProfileExpandCaller fast os base start.cpu b prk info length authority) :
    ∃ out trace, ProfileExpandPath fast os base authority (expandBorrowScope fast os base b) start trace out ∧
      ExpandResult b start.cpu out.cpu prk info length (fun _ => True) ∧ out.fpcr = start.fpcr := by
  let s := start.cpu
  by_cases success : expandStatus b prk info length = 0
  · have room := expand_room_of_success success
    obtain ⟨checked, _, front, _, parameters, _⟩ := c.front.preflight
    let preflight : State := ⟨checked, start.fpcr⟩
    have begun : ProfileExpandPath fast os base authority (expandBorrowScope fast os base b) start _ preflight := .localSteps front c.loaded
    obtain ⟨keyed, _, keyRun, keyResult, keyImages, _⟩ :=
      c.normalize_key preflight front.entry_grants (c.images.localSteps front) parameters success
    have throughKey := begun.append keyRun
    obtain ⟨copied, _, infoRun, _, infoResult, _, _⟩ :=
      c.localMemory.copy_info room throughKey.grants keyImages.wrapper keyResult
    have throughInfo := throughKey.append (ProfileExpandPath.localSteps infoRun keyImages.wrapper)
    have infoImages := keyImages.localSteps infoRun
    obtain ⟨head, _, seedRun, _, inv, _, _⟩ :=
      c.localMemory.seed_loop room throughInfo.grants infoImages.wrapper infoResult
    have throughSeed := throughInfo.append (ProfileExpandPath.localSteps seedRun infoImages.wrapper)
    have seedImages := infoImages.localSteps seedRun
    have reach (iteration : Nat) (use : iteration ≤ hkdfBlockCount length) :
        ∃ state trace, ProfileExpandPath fast os base authority (expandBorrowScope fast os base b) start trace state ∧
          ExpandImages fast os base state.cpu.mem ∧ LoopInvariant base b s state.cpu prk info length iteration := by
      induction iteration with
      | zero => exact ⟨_, _, throughSeed, seedImages, inv⟩
      | succ i ih =>
        obtain ⟨beg, _, path, images, fields⟩ := ih (by omega)
        obtain ⟨next, _, step, nextImages, nextFields, _⟩ :=
          c.expand_block room beg path.grants images fields (by omega)
        exact ⟨next, _, path.append step, nextImages, nextFields⟩
    obtain ⟨last, _, path, images, fields⟩ := reach (hkdfBlockCount length) (Nat.le_refl _)
    obtain ⟨out, _, tail, _, result, _⟩ :=
      c.localMemory.leave_loop room path.grants images.wrapper fields success
    have ran := path.append (ProfileExpandPath.localSteps tail images.wrapper)
    exact ⟨⟨out, last.fpcr⟩, _, ran, result, ran.fpcr⟩
  · obtain ⟨out, _, ran, _, result, _⟩ := c.localMemory.failure_execution success
    exact ⟨⟨out, start.fpcr⟩, _, .localSteps ran c.loaded, result, rfl⟩

end Crypto.HKDFSHA256.ARM64
