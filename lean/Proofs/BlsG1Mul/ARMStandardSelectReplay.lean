import Proofs.BlsG1Mul.ARMStandardReplay
import Proofs.BlsG1Mul.ARMSelectWords

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)

def selectRoundCode : List Instr := selectWord ++ latchCode

private theorem selectRound_checked : checkStraightLine program 260 selectRoundCode = true := by
  decide +kernel

theorem selectRound_replay {base : BitVec 64} {s : State} (bit : Bool) (i : Fin 18)
    (pc : s.pc = base + 260#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (hc : s.readReg64 .x13 = offset i.val)
    (hr1 : s.mem.canRead (dst s) 8 = true)
    (hr2 : s.mem.canRead (src s) 8 = true)
    (hw : s.mem.canWrite (dst s) 8 = true) :
    LinkedExecution base s (decodedEvents selectRoundCode s) (selectRound s) := by
  have effect := selectRound_effect s bit i hbit hc hr1 hr2 hw
  have same : runDecoded selectRoundCode s = selectRound s := by
    simp only [selectRoundCode, run_append, selectRound]
  rw [← same]
  exact fragment selectRound_checked pc loaded (same ▸ effect.status.trans live)

def selectEvents (s : State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => selectEvents s n ++ decodedEvents selectRoundCode (selectSteps s n)

theorem selectSteps_replay {base : BitVec 64} (s : State) (bit : Bool)
    (pc : s.pc = base + 260#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (hc : s.readReg64 .x13 = offset 0)
    (access : ∀ j, j < 18 →
      s.mem.canRead (s.readReg64 .x14 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.readReg64 .x14 + offset j) 8 = true)
    (n : Nat) (bound : n ≤ 18) :
    LinkedExecution base s (selectEvents s n) (selectSteps s n) := by
  have perms := selectSteps_access s bit hbit hc access
  induction n with
  | zero => exact .nil s live
  | succ n ih =>
    have lt : n < 18 := by omega
    have prev := selectSteps_view s bit hbit hc n (by omega) (fun j hj => perms j (by omega))
    have prior := ih (by omega)
    have here : (selectSteps s n).pc = base + 260#64 := by
      rw [prev.pc, if_neg (by omega : n ≠ 18), BitVec.add_zero, pc]
    have p := perms n lt
    have next := selectRound_replay bit ⟨n, lt⟩ here (prior.keeps_code loaded)
      (prev.status.trans live) (prev.bitreg.trans hbit) prev.cursor p.1 p.2.1 p.2.2
    exact prior.append next


#print axioms selectSteps_replay
end Crypto.BlsG1Mul.ARM64.Standard
