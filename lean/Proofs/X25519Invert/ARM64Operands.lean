import Proofs.X25519Invert.ARM64Linked

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)

def CallSite.prepareOffset : CallSite → Nat
  | .square => 0x38
  | .multiply => 0x5c

def CallSite.operands : CallSite → List Arm64.Instr
  | .square => squareOperands
  | .multiply => multiplyOperands

def CallSite.left (site : CallSite) (s : Arm64.State) : BitVec 64 :=
  match site with
  | .square => s.sp + 32
  | .multiply => s.sp

def CallSite.right (site : CallSite) (s : Arm64.State) : BitVec 64 :=
  match site with
  | .square => s.sp + 32
  | .multiply => s.readReg64 .x21

def CallSite.output (site : CallSite) (s : Arm64.State) : BitVec 64 :=
  match site with
  | .square => s.sp
  | .multiply => s.sp + 32

def CallSite.prepare (site : CallSite) (s : Arm64.State) : Arm64.State :=
  runDecoded site.operands s

theorem CallSite.prepare_checked (site : CallSite) :
    checkStraightLine image site.prepareOffset site.operands = true := by
  cases site
  · exact fragments.2.1
  · exact fragments.2.2.2.2.2.1

theorem CallSite.prepare_effect (site : CallSite) (s : Arm64.State) :
    let out := site.prepare s
    out.readReg64 .x0 = site.left s ∧
      out.readReg64 .x1 = site.right s ∧
      out.readReg64 .x2 = site.output s ∧
      out.pc = s.pc + 12#64 ∧ out.sp = s.sp ∧
      out.mem = s.mem ∧ out.status = s.status := by
  cases site <;>
    simp (config := {decide := true}) [CallSite.prepare, CallSite.operands,
      CallSite.left, CallSite.right, CallSite.output, squareOperands, multiplyOperands,
      Crypto.X25519.Mul.Standard.ARM64.mov, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddSub, addWithCarry64_add,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x21, Arm64.Reg.xzr,
      Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem CallSite.prepare_replay (site : CallSite) {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, LinkedReplay base s events (site.prepare s) ∧
      (site.prepare s).pc = base + BitVec.ofNat 64 site.offset := by
  have effect := site.prepare_effect s
  have ready : (site.prepare s).status = .Running := effect.2.2.2.2.2.2.trans live
  obtain ⟨events, replay⟩ := fragment_replay site.prepare_checked pc loaded ready
  refine ⟨events, LinkedReplay.ofLocal (routine := .invert) replay (checkStraightLine_permitted site.prepare_checked), ?_⟩
  rw [effect.2.2.2.1, pc, BitVec.add_assoc]
  cases site <;> rfl

end Crypto.X25519.Invert.ARM64
