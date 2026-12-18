import Proofs.BlsXmdEqual
import Reference.BlsXmd

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)

namespace Crypto.BlsXmd

example (m d : ByteArray) (n : Nat) :
    Crypto.BlsXmd.reference m d n = EthLib.Cryptography.Bls.HashToCurve.expandMessageXmd m d n := rfl

namespace X86_64

example : Stateless.Equal specification.requirements := bls_xmd.equal

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    Crypto.BlsXmd.X86_64.Scheduled c.context env 0 c.cpu log out := run

example {base} (c : Call base) :
    584 ≤ (c.cpu.regs.get .rsp).toNat := c.stackFits

example {base} (c : Call base) :
    specification.stepBound c = 18+c.plan.bodyCost+9 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.context.image = d.context.image ∧ c.plan.msg.size = d.plan.msg.size ∧
    c.plan.dst.size = d.plan.dst.size ∧ c.plan.n = d.plan.n ∧
    c.plan.work = d.plan.work ∧ c.plan.uniform = d.plan.uniform :=
  ⟨same.image,same.msg,same.dst,same.n,same.work,same.uniform⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = 0#64 ∧
    (∀ q, c.context.sc.protected q → ¬c.context.sc.exclusive q →
      out.mem.read q = c.cpu.mem.read q) ∧
    out.ms = none ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) :=
  ⟨h.status,h.frame,h.returned.live,h.returned.pc,h.returned.stack,h.platform,h.returned.preserved⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    ∃ v : ByteList, v.WellFormed ∧ v.size = c.plan.uniform.bytes ∧ v.offset = 24 ∧
      EthLib.Cryptography.Bls.HashToCurve.expandMessageXmd c.plan.msg c.plan.dst c.plan.n = .ok v.bytes ∧
      EncodedByteList (Crypto.X86_64.byteView out.mem) c.plan.uniform.base v := h.value

end X86_64

namespace ARM64

example : Stateless.Equal specification.requirements := bls_xmd.equal

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (run : specification.scheduled c env log out) :
    Crypto.BlsXmd.ARM64.Schedule c.context.code env c.context.image.fast c.context.sha
      Crypto.Kzg.FrPow.ARM64.modelStep (Crypto.Kzg.FrPow.ARM64.modelEnvironment env)
      0 ⟨c.cpu,c.fpcr⟩ log out := run

example {base} (c : Call base) :
    512 ≤ (c.cpu.sp).toNat := c.stackFits

example {base} (c : Call base) :
    specification.stepBound c = 19+c.plan.bodyCost+8 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.context.image = d.context.image ∧ c.plan.msg.size = d.plan.msg.size ∧
    c.plan.dst.size = d.plan.dst.size ∧ c.plan.n = d.plan.n ∧
    c.plan.work = d.plan.work ∧ c.plan.uniform = d.plan.uniform :=
  ⟨same.image,same.msg,same.dst,same.n,same.work,same.uniform⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.readReg64 .x0 = 0#64 ∧
    (∀ q, c.context.sc.protected q → ¬c.context.sc.exclusive q →
      out.cpu.mem.cells q = c.cpu.mem.cells q) ∧
    out.fpcr = c.fpcr ∧ out.cpu.status = .Running ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧
    out.cpu.sp = c.cpu.sp ∧ Crypto.ARM64.Imported.nonvolatile out.cpu = Crypto.ARM64.Imported.nonvolatile c.cpu ∧
    Crypto.ARM64.SHA.PreservedVectors c.cpu out.cpu ∧ out.cpu.fpsr = c.cpu.fpsr ∧
    out.cpu.tpidrEl0 = c.cpu.tpidrEl0 :=
  ⟨h.2.status,h.2.frame,h.1,h.2.live,h.2.returned,h.2.abi.stack,h.2.abi.nonvolatile,
    h.2.abi.vectors,h.2.abi.fpsr,h.2.abi.threadPointer⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    ∃ v : ByteList, v.WellFormed ∧ v.size = c.plan.uniform.bytes ∧ v.offset = 24 ∧
      EthLib.Cryptography.Bls.HashToCurve.expandMessageXmd c.plan.msg c.plan.dst c.plan.n = .ok v.bytes ∧
      EncodedByteList out.cpu.mem c.plan.uniform.base v := h.2.value

end ARM64

namespace RISCV64

example : Stateless.Equal specification.requirements := bls_xmd.equal

example {base} (c : Call base) (env : c.Environment) (log : List (List Crypto.RISCV64.Access)) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env log out) :
    ∃ final, Crypto.BlsXmd.RISCV64.Schedule env.schedule 0 env.machine c.cpu log final out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := run

example {base} (c : Call base) :
    592 ≤ (c.cpu.reg 2#5).toNat := c.stackFits

example {base} (c : Call base) :
    specification.stepBound c = 27+c.plan.bodyCost+16 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.context.image = d.context.image ∧ c.plan.msg.size = d.plan.msg.size ∧
    c.plan.dst.size = d.plan.dst.size ∧ c.plan.n = d.plan.n ∧
    c.plan.work = d.plan.work ∧ c.plan.uniform = d.plan.uniform :=
  ⟨same.image,same.msg,same.dst,same.n,same.work,same.uniform⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10#5 = 0#64 ∧
    (∀ q, c.context.sc.protected q → ¬c.context.sc.exclusive q →
      out.mem.cells q = c.cpu.mem.cells q) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) :=
  ⟨h.status,h.frame,h.returned,h.abi.stack,h.abi.gp,h.abi.tp,h.abi.saved⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    ∃ v : ByteList, v.WellFormed ∧ v.size = c.plan.uniform.bytes ∧ v.offset = 24 ∧
      EthLib.Cryptography.Bls.HashToCurve.expandMessageXmd c.plan.msg c.plan.dst c.plan.n = .ok v.bytes ∧
      EncodedByteList out.mem c.plan.uniform.base v := h.value

end RISCV64

end Crypto.BlsXmd
