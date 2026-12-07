import Proofs.BlsPsi.ARMThroughAffine
import Proofs.BlsPsi.ARMCoordinateSetup
import Proofs.BlsPsi.ARMRealCopy
import Proofs.BlsPsi.ARMDispatch

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsPsi2.ARM64 (PlatformFrame keepX18)

theorem multiplier_trace {base : Address} {s : State} (pc : s.pc = base+140#64)
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s [⟨base+140#64,base+144#64,s.sp,s.sp,[]⟩] (multiplierReady s) := by
  have checkedOne : checked 140 multiplierSetup = true := by decide +kernel
  have state := multiplier_ready s pc
  have observations : decodedEvents multiplierSetup s = [⟨base+140#64,base+144#64,s.sp,s.sp,[]⟩] := by
    change [(⟨s.pc,(multiplierReady s).pc,s.sp,(multiplierReady s).sp,[]⟩ : InstructionObservation)] = _
    rw [pc,state.2.1,state.2.2.2.1]
  obtain ⟨events,path⟩ := fragment_replay checkedOne pc loaded (state.2.2.2.2.trans live)
  rw [path.decoded_events,observations] at path
  exact replay_linked (routine := Image.wrapper) path (checkStraightLine_permitted checkedOne)

structure CoordinateStart {base : Address} (c : Invocation base) (y : Bool) (s : State) : Prop where
  pc : s.pc = base+BitVec.ofNat 64 (realSite y)
  stack : s.sp = c.cpu.sp-384#64
  live : s.status = .Running
  input : s.readReg64 .x20 = c.cpu.readReg64 .x0
  output : s.readReg64 .x19 = c.cpu.readReg64 .x1
  mask : s.readReg64 .x22 = BlsPsi2.finiteMask (!(BlsPsi2.atInfinity (originalPoint c.cpu)))
  constant : s.readReg64 .x21 = (multipliersArea base).base
  platform : PlatformFrame c.cpu s
  outside : ∀ p, ¬(frame c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → s.mem.cells p = (captured c.cpu).mem.cells p

private def keepEntryRegs (i : Nat) : Bool := i == 18 || i == 19 || i == 20 || i == 22

theorem multiplier_arguments {base : Address} {c : Invocation base} {s : State}
    (prepared : ThroughAffine c s) :
    CoordinateStart c false (multiplierReady s) ∧ affineValue c.cpu (multiplierReady s) = affineValue c.cpu s := by
  have effect := multiplier_ready s prepared.pc
  have registers := Crypto.AES128CTR.ARM64.decoded_register_frame keepEntryRegs multiplierSetup s (by decide +kernel)
  have platform : PlatformFrame s (multiplierReady s) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame keepX18 multiplierSetup s (by decide +kernel)
  refine ⟨⟨effect.2.1,effect.2.2.2.1.trans prepared.stack,effect.2.2.2.2.trans prepared.live,
    (registers.regs 20#5 (by decide)).trans prepared.point,
    (registers.regs 19#5 (by decide)).trans prepared.output,
    (registers.regs 22#5 (by decide)).trans prepared.mask,effect.1,
    prepared.platform.trans platform,?_,?_⟩,?_⟩
  · intro p outside
    rw [effect.2.2.1]
    exact prepared.untouched p outside
  · intro p included
    rw [effect.2.2.1]
    exact prepared.savedFrame p included
  · unfold affineValue
    rw [effect.2.2.1]

end Crypto.BlsPsi.ARM64
