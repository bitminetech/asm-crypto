import Proofs.X25519Invert.ARM64Linked

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)

def CallSite.prepareOffset : CallSite → Nat
  | .square => 0x44
  | .multiply => 0x68

def CallSite.rightOffset : CallSite → BitVec 12
  | .square => 32
  | .multiply => 0

def CallSite.prepare (site : CallSite) (s : Arm64.State) : Arm64.State :=
  runDecoded (prepareOperands site.rightOffset) s

theorem CallSite.prepare_checked (site : CallSite) :
    checkStraightLine image site.prepareOffset (prepareOperands site.rightOffset) = true := by
  cases site
  · exact fragments.2.1
  · exact fragments.2.2.2.2.2.1

theorem CallSite.prepare_effect (site : CallSite) (s : Arm64.State) :
    let out := site.prepare s
    out.readReg64 .x0 = s.sp + 32#64 ∧
      out.readReg64 .x1 = s.sp + 32#64 ∧
      out.readReg64 .x2 = s.sp + site.rightOffset.zeroExtend 64 ∧
      out.pc = s.pc + 12#64 ∧ out.sp = s.sp ∧
      out.mem = s.mem ∧ out.status = s.status := by
  cases site <;>
    simp (config := {decide := true}) [CallSite.prepare, CallSite.rightOffset, prepareOperands,
      runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.RegFile.read,
      Arm64.RegFile.write, BitVec.add_assoc]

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
