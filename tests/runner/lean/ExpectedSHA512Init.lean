import Proofs.SHA512Init

open Crypto.Baseline
open EthLib.Cryptography.Hash

example (i : Fin 8) : Crypto.Reference.sha512InitialWord i = (Sha512.IV.get i).toBitVec :=
  Crypto.Reference.sha512InitialWord_eq_ethlib i

example :
    (⟨UInt64.ofBitVec (Crypto.Reference.sha512InitialWord 0), UInt64.ofBitVec (Crypto.Reference.sha512InitialWord 1),
      UInt64.ofBitVec (Crypto.Reference.sha512InitialWord 2), UInt64.ofBitVec (Crypto.Reference.sha512InitialWord 3),
      UInt64.ofBitVec (Crypto.Reference.sha512InitialWord 4), UInt64.ofBitVec (Crypto.Reference.sha512InitialWord 5),
      UInt64.ofBitVec (Crypto.Reference.sha512InitialWord 6), UInt64.ofBitVec (Crypto.Reference.sha512InitialWord 7)⟩ :
      Sha512.State) = Sha512.initial :=
  Crypto.Reference.sha512Initial_eq_ethlib

namespace Crypto.SHA512.ARM64

open Crypto.ARM64.Imported
open Crypto.KzgFrNeg.ARM64 (FramedExecution modelStep modelEnvironment)

example : Stateless.Equal sha512_init.requirements := sha512_init.equal

example {base} (c : Invocation base) :
    stateRegion c.cpu = ⟨c.cpu.readReg64 .x0, 200⟩ ∧
    writtenRegion c.cpu = ⟨c.cpu.readReg64 .x0, 72⟩ ∧
    ivRegion c.cpu = ⟨c.cpu.pc + 0x878#64, 64⟩ ∧
    specification.stepBound c = 12 := ⟨rfl, by simp [writtenRegion, Crypto.HMACSHA256.regionSlice, stateRegion, buffer],
    rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out
    (run : specification.scheduled c env events out) : NoStateReads c events := run.2

example {base} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedExecution (initImage base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ 12 ∧ InitResult c out :=
  sha512_init.referenceWithFPCR c env fpcr

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧
    ModeledCPUABI c.cpu out ∧
    (∀ i : Fin 8, out.mem.read64 (c.cpu.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) =
      (Sha512.IV.get i).toBitVec) ∧ out.mem.read64 (c.cpu.readReg64 .x0 + 64) = 0 ∧
    (∀ p, (stateRegion c.cpu).Contains p → ¬(writtenRegion c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returns, r.running, r.abi, r.words, r.count,
    fun p tail outside => r.unchanged p (.inl (.inr (.inr ⟨tail, outside⟩))) outside⟩

end Crypto.SHA512.ARM64

namespace Crypto.SHA512.X86_64

open X86
open Crypto.X86_64 (platformState savedReg)
open Crypto.Poly1305.X86_64 (ScheduledExecution)

example : Stateless.Equal sha512_init.requirements := sha512_init.equal

example {base} (c : Invocation base) :
    stateRegion c.cpu = ⟨c.cpu.regs.get .rdi, 200⟩ ∧
    writtenRegion c.cpu = ⟨c.cpu.regs.get .rdi, 72⟩ ∧
    ivRegion c.cpu = ⟨c.cpu.rip + 0x9b0#64, 64⟩ ∧
    linkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧
    specification.stepBound c = 20 := ⟨rfl, by simp [writtenRegion, Crypto.HMACSHA256.regionSlice, stateRegion, buffer],
    rfl, rfl, rfl⟩

example {base} (c : Invocation base) (env : c.Environment) events out
    (run : specification.scheduled c env events out) :
    ScheduledExecution X86Code base c.authority env 0 c.cpu events out ∧ NoStateReads c events := run

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState c.cpu ∧
    (∀ i : Fin 8, out.mem.readSize .q (c.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) =
      (Sha512.IV.get i).toBitVec) ∧ out.mem.readSize .q (c.cpu.regs.get .rdi + 64) = 0 ∧
    (∀ p, (stateRegion c.cpu).Contains p → ¬(writtenRegion c.cpu).Contains p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.status, r.returns, r.stack, r.live, r.regs, r.platform, r.words, r.count,
    fun p tail outside => r.unchanged p (.inl (.inr (.inr (.inr ⟨tail, outside⟩)))) outside⟩

end Crypto.SHA512.X86_64

namespace Crypto.SHA512.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree OpSchedule polyInstruction)
open Crypto.Poly1305.RISCV64 (ScheduledExecution Op)

example : Stateless.Equal sha512_init.requirements := sha512_init.equal

example {base} (c : Invocation base) :
    stateRegion c.cpu = ⟨c.cpu.reg 10#5, 200⟩ ∧
    writtenRegion c.cpu = ⟨c.cpu.reg 10#5, 72⟩ ∧
    ivRegion c.cpu = ⟨c.cpu.pc + 0xb38#64, 64⟩ ∧
    specification.stepBound c = 21 := ⟨rfl, by simp [writtenRegion, Crypto.HMACSHA256.regionSlice, stateRegion, buffer],
    rfl, rfl⟩

example {base} (c : Invocation base) (env : sha512_init.SailEnvironment c)
    (events : List (List Access)) (out : CPU) (final : Machine)
    (run : sha512_init.sailTransfer.specification.scheduled c env events (out, final)) :
    ScheduledExecution RISCV64Code base env.legacy.schedule 0 c.cpu rvOps events out ∧ NoStateReads c events ∧
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0
        env.machine c.cpu events final out ∧ StateAgrees final out ∧ SystemRegistersAgree env.machine final :=
  ⟨run.1.1, run.1.2, run.2⟩

example {base} (c : Invocation base) (out : CPU) (r : specification.result c out) :
    out.reg 10#5 = 0 ∧ out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i : Fin 8, out.mem.read64 (c.cpu.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) =
      (Sha512.IV.get i).toBitVec) ∧ out.mem.read64 (c.cpu.reg 10#5 + 64) = 0 ∧
    (∀ p, (stateRegion c.cpu).Contains p → ¬(writtenRegion c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returns, r.regs _ (by decide) (by decide), r.regs _ (by decide) (by decide),
    r.regs _ (by decide) (by decide), r.words, r.count,
    fun p tail outside => r.unchanged p (.inl (.inr (.inr ⟨tail, outside⟩))) outside⟩

end Crypto.SHA512.RISCV64
