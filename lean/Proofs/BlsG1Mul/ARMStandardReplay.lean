import Proofs.BlsG1Mul.ARMStandardView

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_codeLoaded checkStraightLine
  fragment_replay checkStraightLine_permitted run_append decodeAt)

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

theorem site {base : BitVec 64} {s : State} {off : Nat} {op : Instr}
    (checked : decodeAt program off = some op) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (loaded : (program base).CodeLoaded s.mem)
    (form : Operation op) (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution base s [instructionObservation op s] (execute op s) := by
  have fetched : (program base).fetch s.pc = some op := by
    have atSite : (s.pc - base).toNat = off := by
      rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact checked
  exact .step (routine := .wrapper) form live fetched
    (Crypto.ARM64.Imported.loaded_fetch_of_fetch loaded fetched) (.nil _ next)

theorem Child.replay (c : Child) {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.argumentOffset)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution base s (c.events s) (c.entered s) := by
  have arithmetic (c : Child) : c.argumentOffset + c.args.length * 4 = c.callOffset ∧ c.callOffset < 2^64 := by
    cases c <;> decide +kernel
  have ready : (runDecoded c.args s).status = .Running := by cases c <;> exact live
  have built := fragment c.checked.1 pc loaded ready
  let t := runDecoded c.args s
  have target : t.pc = base + BitVec.ofNat 64 c.callOffset := by
    have next : t.pc = s.pc + BitVec.ofNat 64 (c.args.length * 4) := by
      cases c <;> simp (config := {decide := true}) [t, Child.args, runDecoded,
        execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
        State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
        BitVec.add_assoc, addWithCarry64_add]
    rw [next, pc, BitVec.add_assoc, ← BitVec.ofNat_add, (arithmetic c).1]
  have next : (execute c.jump t).status = .Running := by cases c <;> exact live
  have replay := site c.checked.2 target (arithmetic c).2 (built.keeps_code loaded)
    (.common (.call _)) ready next
  exact built.append replay


#print axioms Child.replay
end Crypto.BlsG1Mul.ARM64.Standard
