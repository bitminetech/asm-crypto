import Proofs.BlsMillerDouble.ARMEqual
import Proofs.BlsMillerDouble.RISCVEqual
import Proofs.BlsMillerDouble.Reference

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

open Crypto.Baseline
namespace Crypto.BlsMillerDouble

open EthLib.Cryptography.Bls (G2 Fp Fp2 Fp12)

example (t : G2) (xp yp : Fp) (f : Fp12) :
    ((tangent t xp yp).next, f.square * (tangent t xp yp).line) =
      EthLib.Cryptography.Bls.millerDouble t xp yp f := ethlib t xp yp f

namespace ARM64

open Crypto.BlsMiller (readP readQ)
open Crypto.BlsG2Double (readPoint pointValue)
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.BlsMiller.ARM64 (FramedSchedule framedStep framedAmbient)

example : Stateless.Equal specification.requirements := bls_miller_double.equal

example {base} (c : Caller base) :
    c.cpu.pc = base ∧ (locations c.cpu).bank .state = ⟨c.cpu.readReg64 .x0,288⟩ ∧
    (c.cpu.readReg64 .x0).toNat % 8 = 0 ∧
    (locations c.cpu).scalar = ⟨c.cpu.readReg64 .x1,96⟩ ∧ (c.cpu.readReg64 .x1).toNat % 8 = 0 ∧
    (locations c.cpu).bank .line = ⟨c.cpu.readReg64 .x2,288⟩ ∧ (c.cpu.readReg64 .x2).toNat % 8 = 0 ∧
    ((locations c.cpu).bank .state).Disjoint ((locations c.cpu).bank .line) ∧
    (locations c.cpu).stack 864 = ⟨c.cpu.sp - 1248#64,1248⟩ := by
  have b := c.entry.ctx.bounds
  exact ⟨c.entry.pc,rfl,b.aligned.bank .state,rfl,b.aligned.scalar,rfl,b.aligned.bank .line,
    b.space.valid.disjoint _ _ (by decide),rfl⟩

example {base} (c : Caller base) :
    specification.stepBound c =
      if infinity (locations c.cpu) c.cpu.mem then 10401 else 15874 := by
  change capture.length + bodyCount (infinity (locations c.cpu) c.cpu.mem) + release.length = _
  cases infinity (locations c.cpu) c.cpu.mem <;> decide +kernel

example {base} (c : Caller base) (out : Arm64.State) (ok : specification.result c out) :
    let expected := reference (readPoint c.cpu.mem (c.cpu.readReg64 .x0)) (readP c.cpu.mem (c.cpu.readReg64 .x1))
    pointValue out.mem (c.cpu.readReg64 .x0) = expected.point ∧
    pointValue out.mem (c.cpu.readReg64 .x2) = expected.line ∧
    out.readReg64 .x0 = 0#64 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    ModeledCPUABI c.cpu out ∧ out.status = .Running ∧
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p :=
  ⟨ok.outcome.point,ok.outcome.line,ok.outcome.status,ok.outcome.link,ok.outcome.abi.stack,
    ok.outcome.abi.x18_to_x30 ⟨18,by decide⟩ (by decide),ok.outcome.abi.vectors,
    ok.outcome.abi,ok.outcome.live,ok.frame⟩

example {base} (c : Caller base) (env : c.Environment) (es : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (BlsMiller.ARM64.program false base) env 0 c.cpu es out ∧
    (∀ fpcr : BitVec 32, FramedSchedule false base env framedStep (framedAmbient env) 0
      ⟨c.cpu,fpcr⟩ es ⟨out,fpcr⟩) ∧
    ∃ serial, BlsMiller.ARM64.Path false base c.cpu es serial ∧ Outcome c.cpu serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end ARM64

namespace RISCV64

open Crypto.BlsMiller (readP readQ)
open Crypto.BlsG2Double (readPoint pointValue)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree RAMWindow)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example : Stateless.Equal specification.requirements := bls_miller_double.equal

example {base} (c : Caller base) :
    c.cpu.pc = base ∧ (locations c.cpu).bank .state = ⟨c.cpu.reg 10,288⟩ ∧
    (c.cpu.reg 10).toNat % 8 = 0 ∧
    (locations c.cpu).scalar = ⟨c.cpu.reg 11,96⟩ ∧ (c.cpu.reg 11).toNat % 8 = 0 ∧
    (locations c.cpu).bank .line = ⟨c.cpu.reg 12,288⟩ ∧ (c.cpu.reg 12).toNat % 8 = 0 ∧
    ((locations c.cpu).bank .state).Disjoint ((locations c.cpu).bank .line) ∧
    (locations c.cpu).stack 816 = ⟨c.cpu.reg 2 - 1200#64,1200⟩ := by
  have b := c.resources.bounds
  exact ⟨c.pc,rfl,b.aligned.bank .state,rfl,b.aligned.scalar,rfl,b.aligned.bank .line,
    b.space.valid.disjoint .state .line (by decide),rfl⟩

example {base} (c : Caller base) :
    specification.stepBound c =
      if infinity (locations c.cpu) c.cpu.mem then 23448 else 35647 := by
  change captureOps.length + bodyCount (infinity (locations c.cpu) c.cpu.mem) + releaseOps.length = _
  cases infinity (locations c.cpu) c.cpu.mem <;> decide +kernel

example {base} (c : Caller base) (env : c.Environment) :
    c.cpu.mem.read8 (base + 540#64) = 0x13#8 ∧
    c.cpu.mem.read8 (base + 541#64) = 0x00#8 ∧
    (∀ i : BlsMiller.RISCV64.Image false, RAMWindow (i.addr c.cpu) (byteLength i.bytes + 2)) ∧
    ∀ p, (scope c.cpu).protected p → RAMWindow p 1 :=
  ⟨c.fetchSuffix 0 (by decide),c.fetchSuffix 1 (by decide),env.placement.code,env.placement.data⟩

example {base} (c : Caller base) (out : CPU) (ok : specification.result c out) :
    let expected := reference (readPoint c.cpu.mem (c.cpu.reg 10)) (readP c.cpu.mem (c.cpu.reg 11))
    pointValue out.mem (c.cpu.reg 10) = expected.point ∧
    pointValue out.mem (c.cpu.reg 12) = expected.line ∧
    out.reg 10 = 0 ∧ out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    (out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4) ∧
    ∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p :=
  ⟨ok.outcome.point,ok.outcome.line,ok.outcome.status,ok.outcome.link,ok.outcome.stack,
    ok.outcome.preserved,ok.outcome.platform,ok.frame⟩

example {base} (c : Caller base) (env : c.Environment) (es : List (List Access)) (out : CPU)
    (run : specification.scheduled c env es out) :
    (∃ final, SailRun env.schedule 0 env.machine c.cpu es final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, BlsMiller.RISCV64.Path false c.cpu c.cpu es serial ∧ Outcome c.cpu serial ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end RISCV64
end Crypto.BlsMillerDouble
