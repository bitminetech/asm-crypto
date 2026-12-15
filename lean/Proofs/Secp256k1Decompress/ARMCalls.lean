import Proofs.Secp256k1Decompress.ARMStart

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

inductive Child where
  | lift
  | affine

def Child.arguments : Child → List Instr
  | .lift => []
  | .affine => [.addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .sp 96 false]

def Child.argumentOffset : Child → Nat
  | .lift => 48
  | .affine => 56

def Child.callOffset : Child → Nat
  | .lift => DecompressImage.ARM64.liftSite
  | .affine => DecompressImage.ARM64.affineSite

def Child.target : Child → Nat
  | .lift => DecompressImage.ARM64.liftTarget
  | .affine => DecompressImage.ARM64.affineTarget

def Child.jump (c : Child) : Instr := .bl (BitVec.ofNat 64 (c.target - c.callOffset))

def Child.entered (c : Child) (s : State) : State :=
  runDecoded [c.jump] (runDecoded c.arguments s)

theorem Child.checked (c : Child) :
    checkStraightLine (routineImage DecompressImage.ARM64.instructions)
        c.argumentOffset c.arguments = true ∧ decodeAt c.callOffset = some c.jump := by
  cases c <;> decide +kernel

structure ChildPrepared (c : Child) (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 c.target
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (c.callOffset + 4)
  output : t.readReg64 .x1 = match c with | .lift => s.readReg64 .x1 | .affine => s.sp + 96#64
  first : t.readReg64 .x0 = match c with | .lift => s.readReg64 .x0 | .affine => s.sp
  destination : t.readReg64 .x20 = s.readReg64 .x20
  stack : t.sp = s.sp
  live : t.status = s.status
  memory : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem Child.prepared (c : Child) {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.argumentOffset) : ChildPrepared c base s (c.entered s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [Child.entered, Child.arguments, Child.jump, Child.target,
      Child.callOffset, Child.argumentOffset, DecompressImage.ARM64.liftSite, DecompressImage.ARM64.liftTarget,
      DecompressImage.ARM64.affineSite, DecompressImage.ARM64.affineTarget, runDecoded,
      execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x20, Reg.lr, pc,
      BitVec.add_assoc, Crypto.ARM64.Imported.addWithCarry64_add]

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation addWithCarry64_add)
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

theorem fragment {base : BitVec 64} {s : State} {off : Nat} {code : List Instr}
    (checked : checkStraightLine (routineImage DecompressImage.ARM64.instructions) off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (imagesAt base .main).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) :
    LinkedExecution (imagesAt base) s (decodedEvents code s) (runDecoded code s) := by
  obtain ⟨_, ran⟩ := fragment_replay checked pc loaded live
  exact ran.decoded_events ▸ replay_linked (imageAt := imagesAt base) (routine := Image.main) ran
    (checkStraightLine_permitted checked)

theorem site {base : BitVec 64} {s : State} {off : Nat} {op : Instr}
    (checked : Crypto.Poly1305.ARM64.decodeAt (routineImage DecompressImage.ARM64.instructions) off = some op) (pc : s.pc = base + BitVec.ofNat 64 off)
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
  have callChecked : Crypto.Poly1305.ARM64.decodeAt (routineImage DecompressImage.ARM64.instructions) c.callOffset =
      some c.jump := by cases c <;> decide +kernel
  have replay := site callChecked target (layout c).2 (built.keeps_code loaded) step ready next
  exact built.append replay
end Crypto.Secp256k1.Decompress.ARM64
