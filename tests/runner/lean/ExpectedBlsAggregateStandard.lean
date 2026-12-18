import Proofs.BlsAggregate.ARMFPCR
import Proofs.BlsAggregate.X86Equal
import Proofs.BlsAggregate.RISCVEqual
import Reference.BlsAggregate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

open Crypto.Baseline
namespace Crypto.BlsAggregate

open Crypto.BlsG2Compress (outputBytes)
open EthLib.Cryptography.Bls (BLSSignature)

example (xs : List BLSSignature) :
    reference xs = EthLib.Cryptography.Bls.Signatures.aggregate xs.toArray := rfl

example (xs : List BLSSignature) :
    status xs = if xs.isEmpty then 9#64 else
      if (EthLib.Cryptography.Bls.Signatures.aggregate xs.toArray).toOption.isSome then 0#64 else 8#64 := rfl

namespace X86_64

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)

example : Stateless.Equal (@specification ⟨false⟩).requirements := bls_aggregate.equal
example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.bls_aggregate.equal

variable [FeatureProfile]

example {base} (c : Call base) :
    specification.stepBound c = (entries c.cpu).length * (if hasADX then 1627154 else 1641806) +
      (if hasADX then 509342 else 513560) := by
  change (entries c.cpu).length * roundBound + publishBound + 104 = _
  rw [Nat.add_assoc]
  have a : roundBound = if hasADX then 1627154 else 1641806 := by
    cases ‹FeatureProfile› with
    | mk fast => cases fast <;> decide +kernel
  have b : publishBound + 104 = if hasADX then 509342 else 513560 := by
    cases ‹FeatureProfile› with
    | mk fast => cases fast <;> decide +kernel
  rw [a,b]

example {base} (c : Call base) (env : c.Environment) (es : List Event) (out : Cpu)
    (run : specification.scheduled c env es out) :
    Scheduled hasADX base c.outer env 0 c.cpu es out ∧
    ∃ serial, Path hasADX base (authority base c.cpu c.outer) c.cpu es serial ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p := run

example (s : Cpu) :
    entries s = (Header.read (byteView s.mem) (s.regs.get .rdi)).signatures (byteView s.mem) := rfl

example {base} (c : Call base) :
    c.cpu.rip = base ∧ listBase c.cpu = c.cpu.regs.get .rdi ∧
    output c.cpu = ⟨c.cpu.regs.get .rsi,96⟩ ∧
    (layoutAt c.cpu).area = ⟨c.cpu.regs.get .rsp - 3384#64,3384⟩ ∧
    (output c.cpu).base.toNat % 8 = 0 ∧
    (output c.cpu).Disjoint (layoutAt c.cpu).area :=
  ⟨c.pc,rfl,rfl,rfl,c.invocation.placed.outputAligned,c.invocation.placed.outStack⟩

example {base} (c d : Call base) (same : specification.samePublic c d) :
    header c.cpu = header d.cpu ∧ entries c.cpu = entries d.cpu ∧ output c.cpu = output d.cpu :=
  ⟨same.layout,same.signatures,congrArg (fun x => Region.mk x 96) same.dest⟩

example {base} (c : Call base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax = status (entries c.cpu) ∧
    (∀ sig, EthLib.Cryptography.Bls.Signatures.aggregate (entries c.cpu).toArray = .ok sig →
      outputBytes (byteView out.mem) (c.cpu.regs.get .rsi) = sig) ∧
    (status (entries c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p →
      out.mem.read p = c.cpu.mem.read p) ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧ out.ms = none :=
  ⟨h.statusEq,h.value,h.failure,h.readonly,h.abi.stack,h.abi.returnPC,h.abi.saved,h.platform,h.abi.live⟩

end X86_64

namespace ARM64

example : Stateless.Equal specification.requirements := bls_aggregate.equal

example : roundBound = 734429 := by decide +kernel
example : publishBound + 55 = 239704 := by decide +kernel
example {base} (c : Call base) :
    specification.stepBound c = (entries c.cpu).length * 734429 + 239704 := by
  change (entries c.cpu).length * roundBound + publishBound + _ = _
  rw [Nat.add_assoc]
  rfl

example {base} (c : Call base) (env : c.Environment) (out : Arm64.State)
    (es : List Crypto.ARM64.Imported.InstructionObservation) (run : specification.scheduled c env es out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu es out := run

example (s : Arm64.State) :
    entries s = (Header.read s.mem (s.readReg64 .x0)).signatures s.mem := rfl

example {base} (c : Call base) :
    c.cpu.pc = base ∧ listBase c.cpu = c.cpu.readReg64 .x0 ∧
    output c.cpu = ⟨c.cpu.readReg64 .x1,96⟩ ∧
    (layoutAt c.cpu).area = ⟨c.cpu.sp - 3552#64,3552⟩ ∧
    (output c.cpu).base.toNat % 8 = 0 ∧
    (output c.cpu).Disjoint (layoutAt c.cpu).area :=
  ⟨c.pc,rfl,rfl,rfl,c.invocation.placed.outputAligned,c.invocation.placed.outStack⟩

example {base} (c d : Call base) (same : specification.samePublic c d) :
    header c.cpu = header d.cpu ∧ entries c.cpu = entries d.cpu ∧ output c.cpu = output d.cpu :=
  ⟨same.layout,same.signatures,congrArg (fun x => Region.mk x 96) same.dest⟩

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    out.readReg64 .x0 = status (entries c.cpu) ∧
    (∀ sig, EthLib.Cryptography.Bls.Signatures.aggregate (entries c.cpu).toArray = .ok sig →
      outputBytes (out.mem) (c.cpu.readReg64 .x1) = sig) ∧
    (status (entries c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(layoutAt c.cpu).area.Contains p →
      ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.sp = c.cpu.sp ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    (∀ i : Fin 12, out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
      c.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)) ∧
    out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0 :=
  ⟨h.status,h.value,h.failure,h.frame,h.stackRestored,h.pc,h.live,h.saved,h.platform⟩

end ARM64

namespace RISCV64

example : Stateless.Equal specification.requirements := bls_aggregate.equal

example : roundBound = 3294375 := by decide +kernel
example : publishBound + 437 = 519642 := by decide +kernel
example {base} (c : Call base) :
    specification.stepBound c = (entries c.cpu).length * 3294375 + 519642 := by
  change (entries c.cpu).length * roundBound + publishBound + _ = _
  rw [Nat.add_assoc]
  rfl

example {base} (c : Call base) (env : c.Environment) (out : Crypto.RISCV64.CPU)
    (es : List (List Crypto.RISCV64.Access)) (run : specification.scheduled c env es out) :
    ∃ final, Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule 0 env.machine c.cpu es final out ∧
      Crypto.BlsG2Uncompress.RISCV64.Scheduled env.schedule 0 env.machine c.cpu es final out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := run

example (s : Crypto.RISCV64.CPU) :
    entries s = (Header.read s.mem (s.reg 10#5)).signatures s.mem := rfl

example {base} (c : Call base) :
    c.cpu.pc = base ∧ listBase c.cpu = c.cpu.reg 10#5 ∧
    output c.cpu = ⟨c.cpu.reg 11#5,96⟩ ∧
    (layoutAt c.cpu).area = ⟨c.cpu.reg 2#5 - 3600#64,3600⟩ ∧
    (output c.cpu).base.toNat % 8 = 0 ∧
    (output c.cpu).Disjoint (layoutAt c.cpu).area :=
  ⟨c.pc,rfl,rfl,rfl,c.invocation.placed.outputAligned,c.invocation.placed.outStack⟩

example {base} (c d : Call base) (same : specification.samePublic c d) :
    header c.cpu = header d.cpu ∧ entries c.cpu = entries d.cpu ∧ output c.cpu = output d.cpu :=
  ⟨same.layout,same.signatures,congrArg (fun x => Region.mk x 96) same.dest⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10#5 = status (entries c.cpu) ∧
    (∀ sig, EthLib.Cryptography.Bls.Signatures.aggregate (entries c.cpu).toArray = .ok sig →
      outputBytes (out.mem) (c.cpu.reg 11#5) = sig) ∧
    (status (entries c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) ∧
    (∀ p, (scopeAt base c.cpu).protected p → ¬(layoutAt c.cpu).area.Contains p →
      ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.reg 2#5 = c.cpu.reg 2#5 ∧ out.pc = c.cpu.reg 1#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.status,h.value,h.failure,h.frame,h.stackRestored,h.pc,h.saved,h.gp,h.tp⟩

end RISCV64

end Crypto.BlsAggregate
