import Proofs.Secp256k1PublicKey.ARMLinked

namespace Crypto.Secp256k1.PublicKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

inductive Child where
  | multiply
  | affine

def Child.arguments : Child → List Instr
  | .multiply => [.addSubImm .W64 .ADD .x2 .sp 128 false, .addSubImm .W64 .ADD .x1 .sp 0 false,
      .addSubImm .W64 .ADD .x0 .sp 32 false]
  | .affine => [.addSubImm .W64 .ADD .x0 .sp 128 false, .addSubImm .W64 .ADD .x1 .sp 224 false]

def Child.argumentOffset : Child → Nat
  | .multiply => 208
  | .affine => 224

def Child.callOffset : Child → Nat
  | .multiply => PublicKeyImage.ARM64.mulSite
  | .affine => PublicKeyImage.ARM64.affineSite

def Child.target : Child → Nat
  | .multiply => PublicKeyImage.ARM64.mulTarget
  | .affine => PublicKeyImage.ARM64.affineTarget

def Child.jump (c : Child) : Instr := .bl (BitVec.ofNat 64 (c.target - c.callOffset))

def Child.entered (c : Child) (s : State) : State :=
  runDecoded [c.jump] (runDecoded c.arguments s)

theorem Child.checked (c : Child) :
    checkStraightLine (routineImage PublicKeyImage.ARM64.instructions)
        c.argumentOffset c.arguments = true ∧ decodeAt c.callOffset = some c.jump := by
  cases c <;> decide +kernel

structure ChildPrepared (c : Child) (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 c.target
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (c.callOffset + 4)
  output : t.readReg64 (match c with | .multiply => .x2 | .affine => .x1) = s.sp + (match c with | .multiply => 128#64 | .affine => 224#64)
  first : t.readReg64 (match c with | .multiply => .x1 | .affine => .x0) = s.sp + (match c with | .multiply => 0#64 | .affine => 128#64)
  generator : c = .multiply → t.readReg64 .x0 = s.sp + 32#64
  stack : t.sp = s.sp
  live : t.status = s.status
  memory : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem Child.prepared (c : Child) {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.argumentOffset) : ChildPrepared c base s (c.entered s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [Child.entered, Child.arguments, Child.jump, Child.target,
      Child.callOffset, Child.argumentOffset, PublicKeyImage.ARM64.mulSite, PublicKeyImage.ARM64.mulTarget,
      PublicKeyImage.ARM64.affineSite, PublicKeyImage.ARM64.affineTarget, runDecoded,
      execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.lr, pc,
      BitVec.add_assoc, Crypto.ARM64.Imported.addWithCarry64_add]

end Crypto.Secp256k1.PublicKey.ARM64
