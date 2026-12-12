import Proofs.BlsFp2MulNrStandard.ARMTail

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.Poly1305.ARM64 (Replay)

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem run_sub {base : Word} {c : Call base} {s : State} (ready : Ready c false s) :
    ∃ events, Replay (scalar base false) s Crypto.BlsFpSub.ARM64.Standard.fullCode events (finishChild s) ∧
      Path base s events (finishChild s) := by
  obtain ⟨events, h, path⟩ := sub_path (subCall ready)
  have cpu : (subCall ready).cpu = s := rfl
  rw [cpu, finish_child_spec] at h path
  exact ⟨events, h, path⟩

theorem run_add {base : Word} {c : Call base} {s : State} (ready : Ready c true s) :
    ∃ events, Replay (scalar base true) s Crypto.BlsFpAdd.ARM64.Standard.fullCode events (finishSum s) ∧
      Path base s events (finishSum s) := by
  obtain ⟨events, h, path⟩ := add_path (addCall ready)
  have cpu : (addCall ready).cpu = s := rfl
  rw [cpu, finish_sum_spec] at h path
  exact ⟨events, h, path⟩

theorem run {base : Word} (c : Call base) :
    ∃ r : Routes c, Path base c.cpu r.observations (finish base c.cpu) := by
  obtain ⟨ev0, entryReplay, enter⟩ := entry_path c
  let l := first_ready c enter
  obtain ⟨ev1, replay1, path1⟩ := run_sub l
  have p1 := enter.append path1
  obtain ⟨ev2, middleReplay, middle⟩ := middle_path c l p1
  have p2 := p1.append middle
  let h := last_ready c l p2
  obtain ⟨ev3, replay3, path3⟩ := run_add h
  have p3 := p2.append path3
  obtain ⟨ev4, exitReplay, tail⟩ := exit_path c l h p3
  exact ⟨⟨ev0, ev1, ev2, ev3, ev4, entryReplay, middleReplay, exitReplay, l, h, replay1, replay3⟩,
    by simpa [Routes.observations, List.append_assoc] using p3.append tail⟩

end Crypto.BlsFp2MulNrStandard.ARM64
