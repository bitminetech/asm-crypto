import Proofs.BlsG2Mul.ARMLinked

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_codeLoaded checkStraightLine
  fragment_replay checkStraightLine_permitted run_append decodeAt)

open Crypto.ARM64.Linked (Operation)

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
  exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := fun which : Image => which.program base) (routine := Image.wrapper) form live fetched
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
    (.call _) ready next
  exact built.append replay


#print axioms Child.replay
end Crypto.BlsG2Mul.ARM64
