import Proofs.Poly1305Emit

open Crypto.Baseline
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (Key poly1305)
open EthLib.Base.ByteOrder (toLE)

namespace Crypto.Poly1305

private def literalTag (m : Arm64.Memory) (p : BitVec 64) : Vector UInt8 16 :=
  let h := (m.read64 p).toNat + 2 ^ 64 * (m.read64 (p + 8#64)).toNat +
    (2 ^ 64) ^ 2 * (m.read64 (p + 16#64)).toNat
  let s := (m.read64 (p + 48#64)).toNat + 2 ^ 64 * (m.read64 (p + 56#64)).toNat
  toLE 16 (h % (2 ^ 130 - 5) + s)

open EthLib.Cryptography.ChaCha20Poly1305 (clampR poly1305Key macData)

example {m : Arm64.Memory} {state : BitVec 64} {tag : Vector UInt8 16}
    (r : EmitTagMatches m state tag) (key : Key) (message : ByteArray) (r0 r1 : Nat)
    (clamped : r0 + 2 ^ 64 * r1 = clampR key) (limb : r1 % 4 = 0)
    (accumulator : stateAccumulator m state = macAccumulator r0 r1 message)
    (addend : stateAddend m state = keyAddend key) :
    tag = poly1305 key message :=
  r.ethlib key message (mac_emit_state key message r0 r1 clamped limb accumulator addend)

example {m : Arm64.Memory} {state : BitVec 64} {tag : Vector UInt8 16}
    (r : EmitTagMatches m state tag) (key : Key) (nonce : Vector UInt8 12)
    (aad ciphertext : ByteArray) (r0 r1 : Nat)
    (clamped : r0 + 2 ^ 64 * r1 = clampR (poly1305Key key nonce)) (limb : r1 % 4 = 0)
    (accumulator : stateAccumulator m state = aeadAccumulator r0 r1 aad ciphertext)
    (addend : stateAddend m state = keyAddend (poly1305Key key nonce)) :
    tag = poly1305 (poly1305Key key nonce) (macData aad ciphertext) :=
  r.ethlib _ _ (aead_emit_state key nonce aad ciphertext r0 r1 clamped limb accumulator addend)

namespace ARM64
open Crypto.ARM64.Imported

example : Stateless.Equal poly1305_emit.requirements := poly1305_emit.equal

example {base} (c : EmitInvocation base) :
    (emitStateRegion c.cpu).base = c.cpu.readReg64 .x0 ∧ (emitStateRegion c.cpu).bytes = 64 ∧
    (tagRegion c.cpu).base = c.cpu.readReg64 .x1 ∧ (tagRegion c.cpu).bytes = 16 ∧
    emitSpecification.stepBound c = 14 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : EmitInvocation base) (out : FramedState) (r : emitSpecification.result c out) :
    let state := c.cpu.readReg64 .x0
    let tag := readBytes out.cpu.mem (c.cpu.readReg64 .x1) 16
    tag = literalTag c.cpu.mem state ∧
    (∀ key message, EthLibEmitState c.cpu.mem state key message → tag = poly1305 key message) ∧
    out.cpu.readReg64 .x0 = 0#64 ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧
    out.cpu.sp = c.cpu.sp ∧ out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18 ∧
    ModeledCPUABI c.cpu out.cpu ∧ out.cpu.vregs = c.cpu.vregs ∧ out.fpcr = c.fpcr ∧
    (∀ p, (emitScope base c.cpu).protected p → ¬(tagRegion c.cpu).Contains p →
      out.cpu.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.1.tag.exactBytes, r.1.tag.ethlib, r.1.status, r.1.returns, r.1.abi.stack,
    r.1.abi.x18_to_x30 ⟨18, by decide⟩ (by decide), r.1.abi, r.1.abi.vectors, r.2, r.1.unchanged⟩

example {base} (c : EmitInvocation base) (env : c.Environment) trace (out : FramedState)
    (run : emitSpecification.scheduled c env trace out) :
    FramedInitSchedule (emitImage base) env initFramedStep (initFramedAmbient env) 0
      ⟨c.cpu, c.fpcr⟩ trace out :=
  run.2

example (s : Arm64.State) (i : Arm64.Instr) (member : i ∈ emitProgram)
    (live : (Crypto.ChaCha20.ARM64.execute i s).status = .Running) :
    let out := Crypto.ChaCha20.ARM64.execute i s
    out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs :=
  let abi := emit_step_abi i member s live
  ⟨abi.x18_to_x30 ⟨18, by decide⟩ (by decide), abi.vectors⟩

example {base scope} {env : BorrowEnvironment scope (fun _ => True)} {hardware ambient before trace out}
    (run : FramedInitSchedule (emitImage base) env hardware ambient 0 before trace out)
    (scalar : ∀ op s t, localInstruction op = true → hardware op s t → t.fpcr = s.fpcr)
    (ambientFrames : ∀ n s, (ambient n s).fpcr = s.fpcr) :
    out.fpcr = before.fpcr :=
  emit_preservesFPCR run scalar ambientFrames
end ARM64

namespace X86_64
open Crypto.X86_64 (byteView)
open X86

example : Stateless.Equal poly1305_emit.requirements := poly1305_emit.equal

example {base} (c : EmitInvocation base) :
    (emitStateRegion c.cpu).base = c.cpu.regs.get .rdi ∧ (emitStateRegion c.cpu).bytes = 64 ∧
    (tagRegion c.cpu).base = c.cpu.regs.get .rsi ∧ (tagRegion c.cpu).bytes = 16 ∧
    (emitLinkRegion c.cpu).base = c.cpu.regs.get .rsp ∧ (emitLinkRegion c.cpu).bytes = 8 ∧
    emitSpecification.stepBound c = 17 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : EmitInvocation base) (out : Cpu) (r : emitSpecification.result c out) :
    let state := c.cpu.regs.get .rdi
    let tag := readBytes (byteView out.mem) (c.cpu.regs.get .rsi) 16
    tag = literalTag (byteView c.cpu.mem) state ∧
    (∀ key message, EthLibEmitState (byteView c.cpu.mem) state key message → tag = poly1305 key message) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ reg, reg ∉ [GPR.rsp, .rax, .rcx, .rdx, .r8, .r9] → out.regs.get reg = c.cpu.regs.get reg) ∧
    out.xmm = c.cpu.xmm ∧ out.mmx = c.cpu.mmx ∧ out.mxcsr = c.cpu.mxcsr ∧
    out.fsBase = c.cpu.fsBase ∧ out.gsBase = c.cpu.gsBase ∧
    (∀ p, (emitScope base c.cpu).protected p → ¬(tagRegion c.cpu).Contains p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.tag.exactBytes, r.tag.ethlib, r.status, r.returns, r.stack, r.registers,
    r.xmm, r.mmx, r.mxcsr, r.fs, r.gs, r.unchanged⟩
end X86_64

namespace RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine OpSchedule StateAgrees SystemRegistersAgree polyInstruction readGpr)
open poly1305_emit (SailEnvironment sailTransfer)

example : Stateless.Equal poly1305_emit.requirements := poly1305_emit.equal

example {base} (c : EmitInvocation base) :
    (emitStateRegion c.cpu).base = c.cpu.reg 10#5 ∧ (emitStateRegion c.cpu).bytes = 64 ∧
    (tagRegion c.cpu).base = c.cpu.reg 11#5 ∧ (tagRegion c.cpu).bytes = 16 ∧
    (emitImageRegion base).bytes = 90 ∧ sailTransfer.specification.stepBound c = 27 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : EmitInvocation base) (out : CPU × Machine)
    (r : sailTransfer.specification.result c out) :
    let state := c.cpu.reg 10#5
    let tag := readBytes out.1.mem (c.cpu.reg 11#5) 16
    tag = literalTag c.cpu.mem state ∧
    (∀ key message, EthLibEmitState c.cpu.mem state key message → tag = poly1305 key message) ∧
    out.1.reg 10#5 = 0#64 ∧ out.1.pc = c.cpu.reg 1#5 ∧
    out.1.reg 2#5 = c.cpu.reg 2#5 ∧ out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ p, (emitScope base c.cpu).protected p → ¬(tagRegion c.cpu).Contains p →
      out.1.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.tag.exactBytes, r.tag.ethlib, r.status, r.returns, r.abi _ (by decide), r.abi _ (by decide),
    r.abi _ (by decide), r.unchanged⟩

example {base} (c : EmitInvocation base) (env : SailEnvironment c) events (out : CPU × Machine)
    (run : sailTransfer.specification.scheduled c env events out) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu events out.2 out.1 ∧ StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 :=
  run.2

example {base} (c : EmitInvocation base) (env : SailEnvironment c) events (out : CPU × Machine)
    (run : sailTransfer.specification.scheduled c env events out)
    (r : sailTransfer.specification.result c out) :
    readGpr out.2 10#5 = some 0#64 ∧ readGpr out.2 2#5 = readGpr env.machine 2#5 ∧
    readGpr out.2 3#5 = readGpr env.machine 3#5 ∧ readGpr out.2 4#5 = readGpr env.machine 4#5 := by
  have arrived := run.2.2.1.regs.gprs
  refine ⟨(arrived 10#5).trans (congrArg some r.status), ?_, ?_, ?_⟩
  all_goals rw [arrived, env.initial.regs.gprs, r.abi _ (by decide)]

end RISCV64
end Crypto.Poly1305
