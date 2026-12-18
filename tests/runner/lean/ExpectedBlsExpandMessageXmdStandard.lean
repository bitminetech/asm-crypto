import Proofs.BlsExpandMessageXmdEqual
import Reference.BlsXmd

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)

namespace Crypto.BlsExpandMessageXmd

example (m d : ByteArray) (n : Nat) :
    Crypto.BlsXmd.reference m d n = EthLib.Cryptography.Bls.HashToCurve.expandMessageXmd m d n := rfl

example (m d : ByteArray) (n work out : Nat) :
    Crypto.BlsXmd.result m d n work out =
      let code : BitVec 64 := if n > 8160 then 11 else
        if work < 4096 + m.size + d.size ∨ out < 24+n then 1 else 0
      (code, if code = 0 then (EthLib.Cryptography.Bls.HashToCurve.expandMessageXmd m d n).toOption else none) := rfl

namespace X86_64

example : Stateless.Equal specification.requirements := bls_expand_message_xmd.equal

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    Crypto.BlsXmd.X86_64.Scheduled c.context env 0 c.cpu log out := run

example {base} (c : Call base) :
    648 ≤ (c.cpu.regs.get .rsp).toNat := c.request.stackFits

example {base} (c : Call base) :
    specification.stepBound c =
      if ok : route c.cpu = .expand then 29+(c.request.plan ok).workerCost else 29 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.context.image = d.context.image ∧ c.request.message.region = d.request.message.region ∧
    c.request.tag.region = d.request.tag.region ∧ len c.cpu = len d.cpu :=
  ⟨same.image,same.msgRegion,same.dstRegion,same.headers.lenEq⟩

example {base} (c : Call base) :
    c.request.reference = Crypto.BlsXmd.result c.request.message.value.bytes c.request.tag.value.bytes
      (len c.cpu).toNat c.request.scratch.extent c.request.uniform.extent := rfl

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = c.request.reference.1 ∧
    (∀ q, c.context.sc.protected q → ¬c.context.sc.exclusive q →
      out.mem.read q = c.cpu.mem.read q) ∧
    out.ms = none ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) :=
  ⟨h.status,h.frame,h.returned.live,h.returned.pc,h.returned.stack,h.platform,h.returned.preserved⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    (match c.request.reference.2 with
    | some bytes =>
      let v : ByteList := ⟨c.request.uniform.extent,24,bytes⟩
      v.WellFormed ∧ EncodedByteList (Crypto.X86_64.byteView out.mem) c.request.uniform.region.base v
    | none =>
      (∀ q, c.request.uniform.region.Contains q → (Crypto.X86_64.byteView out.mem).cells q = (Crypto.X86_64.byteView c.cpu.mem).cells q) ∧
      (∀ q, c.request.scratch.region.Contains q → (Crypto.X86_64.byteView out.mem).cells q = (Crypto.X86_64.byteView c.cpu.mem).cells q)) :=
  h.value

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    (len c.cpu).toNat ≤ 8160 →
    4096+c.request.message.value.bytes.size+c.request.tag.value.bytes.size ≤ c.request.scratch.extent →
    24+(len c.cpu).toNat ≤ c.request.uniform.extent → out.regs.get .rax = 0 := h.enough

end X86_64

namespace ARM64

example : Stateless.Equal specification.requirements := bls_expand_message_xmd.equal

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (run : specification.scheduled c env log out) :
    Crypto.BlsXmd.ARM64.Schedule c.context.code env c.context.image.fast c.context.sha
      Crypto.Kzg.FrPow.ARM64.modelStep (Crypto.Kzg.FrPow.ARM64.modelEnvironment env)
      0 ⟨c.cpu,c.fpcr⟩ log out := run

example {base} (c : Call base) :
    608 ≤ (c.cpu.sp).toNat := c.request.stackFits

example {base} (c : Call base) :
    specification.stepBound c =
      if ok : route (c.context.cpu c.cpu) = .expand then 32+(c.request.plan ok).workerCost else 32 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.context.image = d.context.image ∧ c.request.message.region = d.request.message.region ∧
    c.request.tag.region = d.request.tag.region ∧ len (c.context.cpu c.cpu) = len (d.context.cpu d.cpu) :=
  ⟨same.image,same.msgRegion,same.dstRegion,same.headers.lenEq⟩

example {base} (c : Call base) :
    c.request.reference = Crypto.BlsXmd.result c.request.message.value.bytes c.request.tag.value.bytes
      (len (c.context.cpu c.cpu)).toNat c.request.scratch.extent c.request.uniform.extent := rfl

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.readReg64 .x0 = c.request.reference.1 ∧
    (∀ q, c.context.sc.protected q → ¬c.context.sc.exclusive q →
      out.cpu.mem.cells q = c.cpu.mem.cells q) ∧
    out.fpcr = c.fpcr ∧ out.cpu.status = .Running ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧
    out.cpu.sp = c.cpu.sp ∧ Crypto.ARM64.Imported.nonvolatile out.cpu = Crypto.ARM64.Imported.nonvolatile c.cpu ∧
    Crypto.ARM64.SHA.PreservedVectors c.cpu out.cpu ∧ out.cpu.fpsr = c.cpu.fpsr ∧
    out.cpu.tpidrEl0 = c.cpu.tpidrEl0 :=
  ⟨h.2.status,h.2.frame,h.1,h.2.live,h.2.returned,h.2.abi.stack,h.2.abi.nonvolatile,
    h.2.abi.vectors,h.2.abi.fpsr,h.2.abi.threadPointer⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    (match c.request.reference.2 with
    | some bytes =>
      let v : ByteList := ⟨c.request.uniform.extent,24,bytes⟩
      v.WellFormed ∧ EncodedByteList out.cpu.mem c.request.uniform.region.base v
    | none =>
      (∀ q, c.request.uniform.region.Contains q → out.cpu.mem.cells q = c.cpu.mem.cells q) ∧
      (∀ q, c.request.scratch.region.Contains q → out.cpu.mem.cells q = c.cpu.mem.cells q)) :=
  h.2.value

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    (len (c.context.cpu c.cpu)).toNat ≤ 8160 →
    4096+c.request.message.value.bytes.size+c.request.tag.value.bytes.size ≤ c.request.scratch.extent →
    24+(len (c.context.cpu c.cpu)).toNat ≤ c.request.uniform.extent → out.cpu.readReg64 .x0 = 0 := h.2.enough

end ARM64

namespace RISCV64

example : Stateless.Equal specification.requirements := bls_expand_message_xmd.equal

example {base} (c : Call base) (env : c.Environment) (log : List (List Crypto.RISCV64.Access)) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env log out) :
    ∃ final, Crypto.BlsXmd.RISCV64.Schedule env.schedule 0 env.machine c.cpu log final out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := run

example {base} (c : Call base) :
    704 ≤ (c.cpu.reg 2#5).toNat := c.request.stackFits

example {base} (c : Call base) :
    specification.stepBound c =
      if ok : route (c.context.cpu c.cpu) = .expand then 46+(c.request.plan ok).workerCost else 46 := rfl

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.context.image = d.context.image ∧ c.request.message.region = d.request.message.region ∧
    c.request.tag.region = d.request.tag.region ∧ len (c.context.cpu c.cpu) = len (d.context.cpu d.cpu) :=
  ⟨same.image,same.msgRegion,same.dstRegion,same.headers.lenEq⟩

example {base} (c : Call base) :
    c.request.reference = Crypto.BlsXmd.result c.request.message.value.bytes c.request.tag.value.bytes
      (len (c.context.cpu c.cpu)).toNat c.request.scratch.extent c.request.uniform.extent := rfl

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10#5 = c.request.reference.1 ∧
    (∀ q, c.context.sc.protected q → ¬c.context.sc.exclusive q →
      out.mem.cells q = c.cpu.mem.cells q) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) :=
  ⟨h.status,h.frame,h.returned,h.abi.stack,h.abi.gp,h.abi.tp,h.abi.saved⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    (match c.request.reference.2 with
    | some bytes =>
      let v : ByteList := ⟨c.request.uniform.extent,24,bytes⟩
      v.WellFormed ∧ EncodedByteList out.mem c.request.uniform.region.base v
    | none =>
      (∀ q, c.request.uniform.region.Contains q → out.mem.cells q = c.cpu.mem.cells q) ∧
      (∀ q, c.request.scratch.region.Contains q → out.mem.cells q = c.cpu.mem.cells q)) :=
  h.value

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    (len (c.context.cpu c.cpu)).toNat ≤ 8160 →
    4096+c.request.message.value.bytes.size+c.request.tag.value.bytes.size ≤ c.request.scratch.extent →
    24+(len (c.context.cpu c.cpu)).toNat ≤ c.request.uniform.extent → out.reg 10#5 = 0 := h.enough

end RISCV64

end Crypto.BlsExpandMessageXmd
