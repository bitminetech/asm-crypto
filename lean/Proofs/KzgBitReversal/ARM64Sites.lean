import Proofs.KzgBitReversal.ARM64Serial

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta loaded_fetch_of_fetch)
open Crypto.Poly1305.ARM64 (Replay decodeAt checkStraightLine fragment_replay)
open Crypto.KzgCellIndices.ARM64 (run_append)

def bitReverse : Arm64.Instr := .dataProc1 .W64 .RBIT .x11 .x10
def variableShift : Arm64.Instr := .dataProc2 .W64 .LSRV .x11 .x11 .x9
def decidePair : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .xzr .x10 .x11 .LSL 0, .bCond .CS 48]

private theorem index_sites : indexPair = [bitReverse] ++ [variableShift] ++ decidePair := rfl
private theorem reverse_checked : checkStraightLine image 16 [bitReverse] = true := by decide +kernel
private theorem shift_checked : decodeAt image 20 = some variableShift := by decide +kernel
private theorem comparison_checked : checkStraightLine image 24 decidePair = true := by decide +kernel

theorem shift_effect (s : Arm64.State) :
    runDecoded [variableShift] s =
      (s.writeReg64 .x11 (s.readReg64 .x11 >>> ((s.readReg64 .x9).toNat % 64))).advancePC := by
  simp [runDecoded, variableShift, Arm64.execInstWithSvc, Arm64.execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]

theorem shift_globals (s : Arm64.State) :
    Crypto.ARM64.Imported.GlobalTail (runDecoded [variableShift] s) =
      Crypto.ARM64.Imported.GlobalTail s := by rw [shift_effect]; rfl

theorem shift_no_data (s : Arm64.State) :
    Crypto.ARM64.Imported.dataAccesses variableShift s = [] := rfl

theorem shift_overlay (s g : Arm64.State) :
    runDecoded [variableShift] (Crypto.ARM64.Imported.CPUOverlay s g) =
      Crypto.ARM64.Imported.CPUOverlay (runDecoded [variableShift] s) g := by
  rw [shift_effect, shift_effect]
  rfl

theorem shift_replay {base : Word} (s : Arm64.State) (pc : s.pc = base + 20#64)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, Replay (image base) s [variableShift] events (runDecoded [variableShift] s) := by
  have relative : (s.pc - base).toNat = 20 := by rw [pc, address_delta]; rfl
  have site : (image base).fetch s.pc = some variableShift := by
    change ((image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [relative]
    exact shift_checked
  have done : (runDecoded [variableShift] s).status = .Running := by
    rw [shift_effect]
    exact live
  exact ⟨_, .step live site (loaded_fetch_of_fetch loaded site) (.nil _ done)⟩

theorem index_replay {base : Word} (s : Arm64.State) (entry : s.pc = base + 16#64)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (done : (runDecoded indexPair s).status = .Running) :
    ∃ events, Replay (image base) s indexPair events (runDecoded indexPair s) := by
  let first := runDecoded [bitReverse] s
  let middle := runDecoded [variableShift] first
  have effects : first.pc = s.pc + 4 ∧ first.mem = s.mem ∧ first.status = s.status := by
    simp [first, runDecoded, bitReverse, Arm64.execInstWithSvc, Arm64.execDataProc1, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.writeReg64]
  obtain ⟨pc, mem, status⟩ := effects
  have firstPC : first.pc = base + 20#64 := by
    rw [pc, entry, BitVec.add_assoc]
    rfl
  have middlePC : middle.pc = base + 24#64 := by
    change (runDecoded [variableShift] first).pc = _
    rw [shift_effect]
    change first.pc + 4#64 = _
    rw [firstPC, BitVec.add_assoc]
    rfl
  have middleMem : middle.mem = s.mem := by
    change (runDecoded [variableShift] first).mem = _
    rw [shift_effect]
    exact mem
  have finalLive : (runDecoded decidePair middle).status = .Running := by
    simpa only [index_sites, run_append] using done
  obtain ⟨_, initial⟩ := fragment_replay reverse_checked entry loaded (status.trans live)
  obtain ⟨_, shifted⟩ := shift_replay first firstPC (by rwa [mem]) (status.trans live)
  obtain ⟨_, rest⟩ := fragment_replay comparison_checked middlePC (by rwa [middleMem]) finalLive
  rw [index_sites, run_append, run_append]
  exact ⟨_, (initial.append shifted).append rest⟩

end Crypto.KzgBitReversal.ARM64
