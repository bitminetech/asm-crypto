import Proofs.KzgBitReversal.ARM64Effects
import Proofs.KzgCellIndices.ARM64Loop
import Proofs.Poly1305.ARM64Replay

namespace Crypto.KzgBitReversal.ARM64

open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.KzgCellIndices.ARM64 (run_append)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay)

abbrev image := routineImage arm64Instructions

private theorem guard_checked : checkStraightLine image 0 [zeroSize] = true := by decide +kernel
private theorem return_checked : checkStraightLine image 88 [.ret .lr] = true := by decide +kernel

theorem zero_size_outcome (s : Arm64.State) (zero : s.readReg64 .x2 = 0#64) :
    runDecoded [zeroSize, .ret .lr] s = s.setPC (s.readReg64 .lr) := by
  change s.regs.read 2#5 = 0#64 at zero
  simp [runDecoded, zeroSize, Arm64.execInstWithSvc, Arm64.State.readReg, zero,
    Arm64.State.setPC, Arm64.Reg.lr, Arm64.State.readReg64]

theorem zero_size_replay {base : Address} (s : Arm64.State) (atEntry : s.pc = base)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (zero : s.readReg64 .x2 = 0#64) :
    ∃ events, Replay (image base) s [zeroSize, .ret .lr] events (s.setPC (s.readReg64 .lr)) := by
  let mid := runDecoded [zeroSize] s
  obtain ⟨pc, mem, _, running, _⟩ := skip_effect s
  have guardPC : s.pc = base + 0#64 := by simpa using atEntry
  have exitPC : mid.pc = base + 88#64 := by simpa only [zero, if_true, atEntry] using pc
  obtain ⟨_, first⟩ := fragment_replay guard_checked guardPC loaded (running.trans live)
  obtain ⟨_, last⟩ := fragment_replay return_checked exitPC (by rwa [mem]) (running.trans live)
  have outcome := first.append last
  rw [← run_append] at outcome
  change Replay (image base) s [zeroSize, .ret .lr] _ (runDecoded [zeroSize, .ret .lr] s) at outcome
  rw [zero_size_outcome s zero] at outcome
  exact ⟨_, outcome⟩

end Crypto.KzgBitReversal.ARM64
