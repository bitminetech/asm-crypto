import Proofs.BlsG1Mul.ARMLinked
import Proofs.BlsG1Mul.ARMSelectWords

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_codeLoaded checkStraightLine
  fragment_replay checkStraightLine_permitted run_append)

theorem LinkedExecution.keeps_code {base : BitVec 64} {s t : State}
    {events : List InstructionObservation} (run : LinkedExecution base s events t)
    {image : Program} (loaded : image.CodeLoaded s.mem) : image.CodeLoaded t.mem := by
  induction run with
  | nil => exact loaded
  | @step before _ op _ _ form _ _ _ _ ih =>
    apply ih
    cases form with
    | common admitted =>
      cases admitted with
      | localStep allowed => exact local_codeLoaded _ allowed before loaded
      | call => exact loaded
    | pure effect => simpa only [effect.keepsMemory] using loaded

theorem replay_linked {base : BitVec 64} {routine : Image} {s t : State} {ops : List Instr}
    {visited : List InstructionObservation} (run : Replay (routine.program base) s ops visited t)
    (allowed : ops.all localInstruction = true) : LinkedExecution base s visited t := by
  induction run with
  | nil s live => exact .nil _ live
  | step live site fetch _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact .step (.common (.localStep allowed.1)) live site fetch (ih allowed.2)

theorem fragment {base : BitVec 64} {s : State} {off : Nat} {code : List Instr}
    (checked : checkStraightLine program off code = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (program base).CodeLoaded s.mem) (live : (runDecoded code s).status = .Running) :
    LinkedExecution base s (decodedEvents code s) (runDecoded code s) := by
  obtain ⟨_, ran⟩ := fragment_replay checked pc loaded live
  exact ran.decoded_events ▸ replay_linked (routine := .wrapper) ran (checkStraightLine_permitted checked)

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
#print axioms selectRound_replay
end Crypto.BlsG1Mul.ARM64
