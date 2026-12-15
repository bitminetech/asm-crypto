import Proofs.Secp256k1PointMul.ARMFragments
import Proofs.Secp256k1PointMul.ARMSelectLoop

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation PureOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted decodeAt
  call_state)

theorem fragment {base : BitVec 64} {s : State} {off : Nat} {code : List Instr}
    (checked : checkStraightLine mulImage off code = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (mulImage base).CodeLoaded s.mem) (live : (runDecoded code s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents code s) (runDecoded code s) := by
  obtain ⟨_, ran⟩ := fragment_replay checked pc loaded live
  exact ran.decoded_events ▸ replay_linked (imageAt := imageAt base) (routine := Image.main) ran
    (checkStraightLine_permitted checked)

theorem site {base : BitVec 64} {s : State} {off : Nat} {op : Instr}
    (checked : decodeAt mulImage off = some op) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (loaded : (mulImage base).CodeLoaded s.mem)
    (form : Operation op) (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have fetched : (mulImage base).fetch s.pc = some op := by
    have atSite : (s.pc - base).toNat = off := by
      rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((mulImage base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact checked
  exact .step (routine := Image.main) form live fetched
    (Crypto.ARM64.Imported.loaded_fetch_of_fetch loaded fetched) (.nil _ next)

theorem Child.entered_replay (c : Child) {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.argumentOffset)
    (loaded : (mulImage base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (c.events s) (c.entered s) := by
  have arithmetic (c : Child) : c.argumentOffset + c.arguments.length * 4 = c.callOffset ∧ c.callOffset < 2^64 := by
    cases c <;> decide +kernel
  have ready : (runDecoded c.arguments s).status = .Running := by cases c <;> exact live
  have built := fragment c.checked.1 pc loaded ready
  let t := runDecoded c.arguments s
  have target : t.pc = base + BitVec.ofNat 64 c.callOffset := by
    have next : t.pc = s.pc + BitVec.ofNat 64 (c.arguments.length * 4) := by
      cases c <;> simp (config := {decide := true}) [t, Child.arguments, runDecoded,
        Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
        Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
        Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, Crypto.ARM64.Imported.addWithCarry64_add]
    rw [next, pc, BitVec.add_assoc, ← BitVec.ofNat_add, (arithmetic c).1]
  have step : Operation c.jump := .call _
  have next : (execute c.jump t).status = .Running := by cases c <;> exact live
  have replay := site c.checked.2 target (arithmetic c).2 (built.keeps_code loaded) step ready next
  exact built.append replay

private theorem select_checked : checkStraightLine mulImage 216 selectCode = true := by decide +kernel

def selectEvents (s : State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => selectEvents s n ++ decodedEvents selectCode (selectPrefix s n)

theorem select_replay {base : BitVec 64} (s : State) (bit : Bool) (inv : SelectInput s bit)
    (pc : s.pc = base + 216#64) (loaded : (mulImage base).CodeLoaded s.mem)
    (live : s.status = .Running) (n : Nat) (bound : n ≤ 12) :
    LinkedExecution (imageAt base) s (selectEvents s n) (selectPrefix s n) := by
  induction n with
  | zero => exact .nil s live
  | succ n ih =>
    have before := selectPrefix_effect s bit inv n (by omega)
    have after := selectPrefix_effect s bit inv (n+1) bound
    have here : (selectPrefix s n).pc = base + BitVec.ofNat 64 216 := by
      rw [before.pc, if_pos (by omega), BitVec.add_zero, pc]
    have prior := ih (by omega)
    have now := fragment select_checked here (prior.keeps_code loaded) (after.status.trans live)
    exact prior.append now

private theorem latch_checked : checkStraightLine mulImage 252 mulLatch = true := by decide +kernel

private theorem mask_checked : checkStraightLine mulImage 200 maskCode = true := by decide +kernel

theorem latch_replay {base : BitVec 64} {s : State} (i : Fin 256)
    (pc : s.pc = base + 252#64) (loaded : (mulImage base).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    LinkedExecution (imageAt base) s (decodedEvents mulLatch s) (afterMulLatch s) := by
  exact fragment latch_checked pc loaded ((mulLatch_effect s i counter).status.trans live)

theorem mask_replay {base : BitVec 64} {s : State}
    (pc : s.pc = base + 200#64) (loaded : (mulImage base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents maskCode s) (runDecoded maskCode s) := by
  exact fragment mask_checked pc loaded ((mask_effect s).status.trans live)

private def probeCode : List Instr := examineBit.take 2

private def variableShift : Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x21

private theorem probe_checked : checkStraightLine mulImage 188 probeCode = true ∧
    decodeAt mulImage 196 = some variableShift := by decide +kernel

theorem inspect_replay {base : BitVec 64} {s : State} (bit : Fin 256)
    (pc : s.pc = base + 188#64) (loaded : (mulImage base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 bit.val)
    (read : s.mem.canRead (scalarAddr s bit) 8 = true) :
    LinkedExecution (imageAt base) s (decodedEvents examineBit s) (runDecoded examineBit s) := by
  let t := runDecoded probeCode s
  have effect := inspect_effect s bit counter read
  have sameStatus : (runDecoded examineBit s).status = t.status := rfl
  have good : t.status = .Running := sameStatus.symm.trans (effect.status.trans live)
  have first := fragment probe_checked.1 pc loaded good
  have next : t.pc = base + BitVec.ofNat 64 196 := by
    have nextFinal : t.pc + 4#64 = s.pc + 12#64 := effect.pc
    rw [pc, BitVec.add_assoc] at nextFinal
    change t.pc + 4#64 = base + 200#64 at nextFinal
    change t.pc = base + 196#64
    bv_omega
  have shift := site probe_checked.2 next (by decide) (first.keeps_code loaded)
    (.pure (PureOperation.variableShiftRight64 .x10 .x10 .x21)) good (effect.status.trans live)
  have events : decodedEvents examineBit s = decodedEvents probeCode s ++ [instructionObservation variableShift t] := rfl
  rw [events]
  exact first.append shift

end Crypto.Secp256k1.PointMul.ARM64
