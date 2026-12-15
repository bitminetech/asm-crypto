import Proofs.Secp256k1ECDH.ARMPreparedMemory
import Proofs.Secp256k1PointMul.ARMReplay

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (valid)

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation addWithCarry64_add)
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

theorem fragment {base : BitVec 64} {s : State} {off : Nat} {code : List Instr}
    (checked : checkStraightLine (routineImage ECDHImage.ARM64.instructions) off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (imagesAt base .main).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) :
    LinkedExecution (imagesAt base) s (decodedEvents code s) (runDecoded code s) := by
  obtain ⟨_, ran⟩ := fragment_replay checked pc loaded live
  exact ran.decoded_events ▸ replay_linked (imageAt := imagesAt base) (routine := Image.main) ran
    (checkStraightLine_permitted checked)

theorem site {base : BitVec 64} {s : State} {off : Nat} {op : Instr}
    (checked : Crypto.Poly1305.ARM64.decodeAt (routineImage ECDHImage.ARM64.instructions) off = some op) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (loaded : (imagesAt base .main).CodeLoaded s.mem)
    (form : Operation op) (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (imagesAt base) s [instructionObservation op s] (execute op s) := by
  have fetched : (imagesAt base .main).fetch s.pc = some op := by
    have atSite : (s.pc - base).toNat = off := by
      rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((imagesAt base .main).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact checked
  exact .step (routine := Image.main) form live fetched
    (Crypto.ARM64.Imported.loaded_fetch_of_fetch loaded fetched) (.nil _ next)

def Child.events (c : Child) (s : State) :=
  decodedEvents c.arguments s ++ [instructionObservation c.jump (runDecoded c.arguments s)]

theorem Child.linked (c : Child) {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.argumentOffset)
    (loaded : (imagesAt base .main).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imagesAt base) s (c.events s) (c.entered s) := by
  have layout (c : Child) : c.argumentOffset + c.arguments.length * 4 = c.callOffset ∧ c.callOffset < 2^64 := by
    cases c <;> decide +kernel
  have ready : (runDecoded c.arguments s).status = .Running := by cases c <;> exact live
  have built := fragment c.checked.1 pc loaded ready
  let t := runDecoded c.arguments s
  have target : t.pc = base + BitVec.ofNat 64 c.callOffset := by
    have next : t.pc = s.pc + BitVec.ofNat 64 (c.arguments.length * 4) := by
      cases c <;> simp (config := {decide := true}) [t, Child.arguments, runDecoded,
        Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
        Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
        Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, addWithCarry64_add]
    rw [next, pc, BitVec.add_assoc, ← BitVec.ofNat_add, (layout c).1]
  have step : Operation c.jump := .call _
  have next : (execute c.jump t).status = .Running := by cases c <;> exact live
  have callChecked : Crypto.Poly1305.ARM64.decodeAt (routineImage ECDHImage.ARM64.instructions) c.callOffset =
      some c.jump := by cases c <;> decide +kernel
  have replay := site callChecked target (layout c).2 (built.keeps_code loaded) step ready next
  exact built.append replay

theorem setup_replay {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true) :
    LinkedExecution (imagesAt base) (tested s) (decodedEvents setupMul (tested s)) (mulPrepared s) := by
  have checked : checkStraightLine (routineImage ECDHImage.ARM64.instructions) 136 setupMul = true := by decide +kernel
  have front := (entry_replay c).append (gate_replay c)
  have prep := prepare_mul c yes
  rw [← setup_native_shape]
  exact fragment checked (accepted_pc c yes) (front.keeps_code (c.loaded .main))
    (setup_native_shape s ▸ prep.live)

def mulEntered (s : State) [Prefix s] := Child.multiply.entered (mulPrepared s)

theorem enter_mul {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true) :
    ChildPrepared .multiply base (mulPrepared s) (mulEntered s) :=
  Child.multiply.prepared (prepare_mul c yes).pc

theorem mul_call_replay {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true) :
    LinkedExecution (imagesAt base) s
      (((prefixEvents s ++ decodedEvents gate (entered s)) ++ decodedEvents setupMul (tested s)) ++
        Child.multiply.events (mulPrepared s)) (mulEntered s) := by
  have before := ((entry_replay c).append (gate_replay c)).append (setup_replay c yes)
  have prep := prepare_mul c yes
  exact before.append (Child.multiply.linked prep.pc (before.keeps_code (c.loaded .main)) prep.live)

end Crypto.Secp256k1.ECDH.ARM64
