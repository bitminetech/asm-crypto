import Proofs.Poly1305Init

open Crypto.Baseline
open Crypto.Poly1305 (initWord readKeyWords packWords initStateMemory)
open Crypto.ChaCha20 (readBytes)

namespace Crypto.Poly1305

private def Interpretation (key : Vector UInt8 32) (r s : Nat) : Prop :=
  r = EthLib.Cryptography.ChaCha20Poly1305.clampR key ∧
  s = EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 16 => key[16 + i.val]'(by omega)) ∧
  ∀ message : ByteArray,
    EthLib.Base.ByteOrder.toLE 16
      (EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator r message + s) =
      EthLib.Cryptography.ChaCha20Poly1305.poly1305 key message

private def literalLimb (memory : Arm64.Memory) (key : BitVec 64) : Nat → BitVec 64
  | 3 => memory.read64 key &&& 0x0ffffffc0fffffff#64
  | 4 => memory.read64 (key + 8#64) &&& 0x0ffffffc0ffffffc#64
  | 5 =>
    let high := memory.read64 (key + 8#64) &&& 0x0ffffffc0ffffffc#64
    high + (high >>> 2)
  | 6 => memory.read64 (key + 16#64)
  | 7 => memory.read64 (key + 24#64)
  | _ => 0#64

private theorem literalLimb_eq (memory : Arm64.Memory) (key : BitVec 64) (i : Nat) (within : i < 8) :
    initWord (readKeyWords memory key) i = literalLimb memory key i := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

namespace ARM64
open Crypto.ARM64.Imported (BorrowEnvironment ModeledCPUABI runDecoded)

example : Stateless.Equal poly1305_init.requirements := poly1305_init.equal

example {base} (c : InitInvocation base) :
    (keyRegion c.cpu).base = c.cpu.readReg64 .x0 ∧ (keyRegion c.cpu).bytes = 32 ∧
    (stateRegion c.cpu).base = c.cpu.readReg64 .x1 ∧ (stateRegion c.cpu).bytes = 64 ∧
    initSpecification.stepBound c = 20 := ⟨rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : InitInvocation base) (out : Crypto.ARM64.CallFrame.State)
    (r : initSpecification.result c out) :
    let key := c.cpu.readReg64 .x0
    let dest := c.cpu.readReg64 .x1
    let limb := fun i => out.cpu.mem.read64 (dest + BitVec.ofNat 64 (8 * i))
    (∀ i < 8, limb i = literalLimb c.cpu.mem key i) ∧
    Interpretation (readBytes c.cpu.mem key 32)
      (packWords (limb 3) (limb 4)) (packWords (limb 6) (limb 7)) ∧
    out.cpu.readReg64 .x0 = 0#64 ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧
    out.cpu.sp = c.cpu.sp ∧ out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18 ∧
    ModeledCPUABI c.cpu out.cpu ∧ out.cpu.vregs = c.cpu.vregs ∧ out.fpcr = c.fpcr ∧
    (runDecoded initProgram c.cpu).mem = initStateMemory c.cpu.mem dest (readKeyWords c.cpu.mem key) ∧
    (∀ p, (initScope base c.cpu).protected p → ¬(stateRegion c.cpu).Contains p →
      out.cpu.mem.cells p = c.cpu.mem.cells p) :=
  ⟨fun i bound => (r.1.limbs i bound).trans (literalLimb_eq _ _ i bound), r.1.ethlib, r.1.status, r.1.returns, r.1.abi.stack,
    r.1.abi.x18_to_x30 ⟨18, by decide⟩ (by decide), r.1.abi, r.1.abi.vectors, r.2,
    r.1.serialMemory, r.1.unchanged⟩

example {base} (c : InitInvocation base) (env : c.Environment) trace (out : FramedState)
    (run : initSpecification.scheduled c env trace out) :
    FramedInitSchedule (initImage base) env initFramedStep (initFramedAmbient env) 0
      ⟨c.cpu, c.fpcr⟩ trace out :=
  run.2

example {base scope} {env : BorrowEnvironment scope (fun _ => True)} {hardware ambient before trace out}
    (run : FramedInitSchedule (initImage base) env hardware ambient 0 before trace out)
    (scalarFrames : ∀ op s t, localInstruction op = true → hardware op s t → t.fpcr = s.fpcr)
    (ambientFrames : ∀ n s, (ambient n s).fpcr = s.fpcr) :
    out.fpcr = before.fpcr :=
  run.preservesFPCR scalarFrames ambientFrames
end ARM64

namespace X86_64
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

example : Stateless.Equal poly1305_init.requirements := poly1305_init.equal

example {base} (c : InitInvocation base) :
    (keyRegion c.cpu).base = c.cpu.regs.get .rdi ∧ (keyRegion c.cpu).bytes = 32 ∧
    (stateRegion c.cpu).base = c.cpu.regs.get .rsi ∧ (stateRegion c.cpu).bytes = 64 ∧
    (linkRegion c.cpu).base = c.cpu.regs.get .rsp ∧ (linkRegion c.cpu).bytes = 8 ∧
    initSpecification.stepBound c = 21 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by change initProgram.length = 21; decide +kernel⟩

example {base} (c : InitInvocation base) (out : X86.Cpu) (r : initSpecification.result c out) :
    let key := c.cpu.regs.get .rdi
    let dest := c.cpu.regs.get .rsi
    let source := byteView c.cpu.mem
    let limb := fun i => (byteView out.mem).read64 (dest + BitVec.ofNat 64 (8 * i))
    (∀ i < 8, limb i = literalLimb source key i) ∧
    Interpretation (readBytes source key 32)
      (packWords (limb 3) (limb 4)) (packWords (limb 6) (limb 7)) ∧
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ reg, reg ≠ .rax → reg ≠ .rcx → reg ≠ .rsp → out.regs.get reg = c.cpu.regs.get reg) ∧
    out.xmm = c.cpu.xmm ∧ out.mmx = c.cpu.mmx ∧ out.mxcsr = c.cpu.mxcsr ∧
    out.fsBase = c.cpu.fsBase ∧ out.gsBase = c.cpu.gsBase ∧
    byteView (execute initProgram c.cpu).mem = initStateMemory source dest (readKeyWords source key) ∧
    (∀ p, (initScope base c.cpu).protected p → ¬(stateRegion c.cpu).Contains p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨fun i bound => (r.limbs i bound).trans (literalLimb_eq _ _ i bound), r.ethlib, r.status, r.returns, r.stack, r.registers, r.xmm, r.mmx, r.mxcsr,
    r.fs, r.gs, r.serialMemory, r.unchanged⟩
end X86_64

namespace RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine OpSchedule StateAgrees SystemRegistersAgree polyInstruction readGpr)
open poly1305_init (SailEnvironment sailTransfer)

example : Stateless.Equal poly1305_init.requirements := poly1305_init.equal

example {base} (c : InitInvocation base) :
    (keyRegion c.cpu).base = c.cpu.reg 10#5 ∧ (keyRegion c.cpu).bytes = 32 ∧
    (stateRegion c.cpu).base = c.cpu.reg 11#5 ∧ (stateRegion c.cpu).bytes = 64 ∧
    sailTransfer.specification.stepBound c = 110 :=
  ⟨rfl, rfl, rfl, rfl, by change initProgram.length = 110; decide +kernel⟩

example {base} (c : InitInvocation base) (out : CPU × Machine)
    (r : sailTransfer.specification.result c out) :
    let key := c.cpu.reg 10#5
    let dest := c.cpu.reg 11#5
    let limb := fun i => out.1.mem.read64 (dest + BitVec.ofNat 64 (8 * i))
    (∀ i < 8, limb i = literalLimb c.cpu.mem key i) ∧
    Interpretation (readBytes c.cpu.mem key 32)
      (packWords (limb 3) (limb 4)) (packWords (limb 6) (limb 7)) ∧
    out.1.reg 10#5 = 0#64 ∧ out.1.pc = c.cpu.reg 1#5 ∧
    out.1.reg 2#5 = c.cpu.reg 2#5 ∧ out.1.reg 3#5 = c.cpu.reg 3#5 ∧
    out.1.reg 4#5 = c.cpu.reg 4#5 ∧
    (execute initProgram c.cpu).mem = initStateMemory c.cpu.mem dest (readKeyWords c.cpu.mem key) ∧
    (∀ p, (initScope base c.cpu).protected p → ¬(stateRegion c.cpu).Contains p →
      out.1.mem.cells p = c.cpu.mem.cells p) :=
  ⟨fun i bound => (r.limbs i bound).trans (literalLimb_eq _ _ i bound), r.ethlib, r.status, r.returns, r.abi _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, r.abi _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    r.abi _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, r.serialMemory, r.unchanged⟩

example {base} (c : InitInvocation base) (env : SailEnvironment c) events (out : CPU × Machine)
    (run : sailTransfer.specification.scheduled c env events out) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu events out.2 out.1 ∧ StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 :=
  run.2

example {base} (c : InitInvocation base) (env : SailEnvironment c) events (out : CPU × Machine)
    (run : sailTransfer.specification.scheduled c env events out)
    (result : sailTransfer.specification.result c out) :
    readGpr out.2 10#5 = some 0#64 ∧
    readGpr out.2 2#5 = readGpr env.machine 2#5 ∧
    readGpr out.2 3#5 = readGpr env.machine 3#5 ∧
    readGpr out.2 4#5 = readGpr env.machine 4#5 := by
  have arrived := run.2.2.1.regs.gprs
  refine ⟨(arrived 10#5).trans (congrArg some result.status), ?_, ?_, ?_⟩
  all_goals
    rw [arrived, env.initial.regs.gprs, result.abi _]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end RISCV64
end Crypto.Poly1305
