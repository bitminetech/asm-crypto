import Proofs.KzgBitReversal.ARM64Effects
import Proofs.KzgCellIndices.ARM64Loop
import Proofs.Poly1305.ARM64Replay

namespace Crypto.KzgBitReversal.ARM64

open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.KzgCellIndices.ARM64 (run_append)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay)

abbrev image := routineImage arm64Instructions

private theorem guard_checked : checkStraightLine image 8 [zeroSize] = true := by decide +kernel
private theorem return_checked : checkStraightLine image 96 finish = true := by decide +kernel

theorem zero_size_outcome (s : Arm64.State) (zero : s.readReg64 .x2 = 0#64) :
    runDecoded ([zeroSize] ++ finish) s = (s.writeReg64 .x0 0).setPC (s.readReg64 .lr) := by
  change s.regs.regs 2#5 = 0#64 at zero
  simp [finish, clearStatus, runDecoded, zeroSize, Arm64.execInstWithSvc, Arm64.State.readReg, zero,
    Arm64.State.setPC, Arm64.Reg.lr, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.writeReg, Arm64.State.advancePC]

theorem zero_size_replay {base : Address} (s : Arm64.State) (atEntry : s.pc = base + 8#64)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (zero : s.readReg64 .x2 = 0#64) :
    ∃ events, Replay (image base) s ([zeroSize] ++ finish) events ((s.writeReg64 .x0 0).setPC (s.readReg64 .lr)) := by
  let mid := runDecoded [zeroSize] s
  obtain ⟨pc, mem, _, running, _⟩ := skip_effect s
  have guardPC : s.pc = base + 8#64 := atEntry
  have exitPC : mid.pc = base + 96#64 := by
    rw [pc, if_pos zero, atEntry, BitVec.add_assoc]
    rfl
  obtain ⟨_, first⟩ := fragment_replay guard_checked guardPC loaded (running.trans live)
  obtain ⟨_, last⟩ := fragment_replay return_checked exitPC (by rwa [mem]) (running.trans live)
  have outcome := first.append last
  rw [← run_append] at outcome
  change Replay (image base) s ([zeroSize] ++ finish) _ (runDecoded ([zeroSize] ++ finish) s) at outcome
  rw [zero_size_outcome s zero] at outcome
  exact ⟨_, outcome⟩

end Crypto.KzgBitReversal.ARM64
