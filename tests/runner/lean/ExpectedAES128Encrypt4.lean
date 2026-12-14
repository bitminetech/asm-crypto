import Proofs.AES128Encrypt4

open Crypto.Baseline Crypto.AES128CTR
open EthLib.Cryptography.Aes (roundKey)

set_option maxRecDepth 16384

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported

example {base} (c : Encrypt4Invocation base) (round : Fin 11) (block : Fin 4) :
    blockInPlanes (encrypt4Schedule c.cpu round) block =
      roundKey (Nr := 10) c.schedule round.val (by omega) :=
  c.represented round block

example : Stateless.Equal aes128_encrypt4.requirements := aes128_encrypt4.equal

example : encrypt4Budget = 15860 := by decide +kernel

example {base} (c : Encrypt4Invocation base) :
    encryptScheduleRegion c.cpu = ⟨c.cpu.readReg64 .x0, 704⟩ ∧
    encryptDataRegion c.cpu = ⟨c.cpu.readReg64 .x1, 64⟩ ∧
    encryptStackRegion c.cpu = ⟨c.cpu.sp - 384#64, 384⟩ ∧
    (c.cpu.readReg64 .x0).toNat % 8 = 0 ∧ (c.cpu.readReg64 .x1).toNat % 8 = 0 ∧
    c.cpu.sp.toNat % 16 = 0 ∧ (c.cpu.readReg64 .lr).toNat % 4 = 0 ∧
    c.cpu.pc = base + 0x5f0#64 :=
  ⟨rfl, rfl, rfl, c.scheduleAligned, c.dataAligned, c.regions.aligned, c.linkAligned, c.pc⟩

example {base} (c : Encrypt4Invocation base) (env : c.Environment) :
    ∃ out, CtrSchedule base env 0 c.cpu (encrypt4Events c.cpu) out ∧
      BitsliceFramedSchedule base env 0 ⟨c.cpu, c.fpcr⟩ (encrypt4Events c.cpu) ⟨out, c.fpcr⟩ ∧
      (encrypt4Events c.cpu).length ≤ 15860 ∧
      out.readReg64 .x0 = 0#64 ∧ out.sp = c.cpu.sp ∧ out.pc = c.cpu.readReg64 .lr ∧
      out.status = .Running ∧ RegisterFrame nativeSaved c.cpu out ∧
      (∀ block : Fin 4,
        blockInWords (planeFrom out (c.cpu.readReg64 .x1)) block =
          EthLib.Cryptography.Aes.cipher 10 c.schedule (blockInWords (planeFrom c.cpu (c.cpu.readReg64 .x1)) block)) ∧
      (∀ p, (encrypt4Scope base c.cpu).protected p →
        ¬(⟨c.cpu.sp - 384#64, 384⟩ : Region).Contains p →
        ¬(⟨c.cpu.readReg64 .x1, 64⟩ : Region).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ encrypt4Events c.cpu, CallAccess (encrypt4Scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := encrypt4_scheduled c env
  exact ⟨out, schedule, schedule.bitslice_framed c.fpcr, bound, result.status, result.abi.stack,
    result.abi.pc, result.abi.running, result.platform, result.blocks, result.frame, accesses⟩

example {base} (a b : Encrypt4Invocation base) (envA : a.Environment) (envB : b.Environment)
    (same : PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu)
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      (CtrCostedRun base profile envA 0 a.cpu events outA cost ∧
        BitsliceFramedSchedule base envA 0 ⟨a.cpu, a.fpcr⟩ events ⟨outA, a.fpcr⟩) ∧
      (CtrCostedRun base profile envB 0 b.cpu events outB cost ∧
        BitsliceFramedSchedule base envB 0 ⟨b.cpu, b.fpcr⟩ events ⟨outB, b.fpcr⟩) := by
  obtain ⟨left, right, events, cost, one, two⟩ := aes128_encrypt4.equal.instructionTiming a b envA envB same profile
  have fpA := one.2.preservesFPCR
  have fpB := two.2.preservesFPCR
  cases left
  cases right
  cases fpA
  cases fpB
  exact ⟨_, _, events, cost, one, two⟩

end Crypto.AES128CTR.ARM64

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (memoryEvent)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example {base} (c : Encrypt4Invocation base) (round : Fin 11) (block : Fin 4) :
    blockInPlanes (encrypt4Keys c.cpu round) block =
      roundKey (Nr := 10) c.schedule round.val (by omega) :=
  c.represented round block

example : Stateless.Equal aes128_encrypt4.requirements := aes128_encrypt4.equal

example : encrypt4Budget = 67485 := by decide +kernel

example {base} (c : Encrypt4Invocation base) :
    encryptKeyRegion c.cpu = ⟨c.cpu.reg 10#5, 704⟩ ∧
    encryptDataRegion c.cpu = ⟨c.cpu.reg 11#5, 64⟩ ∧
    encryptStackRegion c.cpu = ⟨c.cpu.reg 2#5 - 432#64, 432⟩ ∧
    (c.cpu.reg 10#5).toNat % 8 = 0 ∧ (c.cpu.reg 11#5).toNat % 8 = 0 ∧
    (c.cpu.reg 2#5).toNat % 16 = 0 ∧ (c.cpu.reg 1#5).toNat % 2 = 0 ∧
    c.cpu.pc = base + 0x910#64 :=
  ⟨rfl, rfl, rfl, c.regions.keyAligned, c.regions.dataAligned, c.regions.aligned, c.link, c.pc⟩

open Crypto.RISCV64.SailPort in
example {base} (c : Encrypt4Invocation base) (env : c.Environment) {events out}
    (ran : c.platform.SystemExecution env events out) :
    ∃ final,
      OpSchedule aesInstruction Op.width Op.step Op.accesses env.schedule
        0 c.platform.machine c.cpu events final out ∧
      RegistersAgree final out ∧ RAMAgrees out.mem final ∧
      ∀ r, IsSystemRegister r → final.regs.get? r = c.platform.machine.regs.get? r := by
  obtain ⟨final, steps, state, system⟩ := ran
  exact ⟨final, steps, state.regs, state.ram, system⟩

example {base} (c : Encrypt4Invocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 c.cpu (encryptEvents c.cpu) out ∧
      c.platform.SystemExecution env (encryptEvents c.cpu) out ∧
      (encryptEvents c.cpu).length ≤ 67485 ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧ out.pc = c.cpu.reg 1#5 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
      (∀ block : Fin 4,
        blockInWords (readPlanesAt out (c.cpu.reg 11#5)) block =
          EthLib.Cryptography.Aes.cipher 10 c.schedule (blockInWords (readPlanesAt c.cpu (c.cpu.reg 11#5)) block)) ∧
      (∀ p, (encrypt4Scope base c.cpu).protected p →
        ¬(⟨c.cpu.reg 2#5 - 432#64, 432⟩ : Region).Contains p →
        ¬(⟨c.cpu.reg 11#5, 64⟩ : Region).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ encryptEvents c.cpu, ∀ a ∈ e, CallAccess (encrypt4Scope base c.cpu) (memoryEvent a) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := encrypt4_scheduled c env
  exact ⟨out, schedule, encrypt4_sail_execution c env schedule accesses, bound, result.status, result.stack,
    result.link, result.saved, result.platform _ (.inl rfl), result.platform _ (.inr rfl),
    result.blocks, result.frame, accesses⟩

example {base} (a b : Encrypt4Invocation base) (envA : a.Environment) (envB : b.Environment)
    (same : Crypto.Poly1305.RISCV64.PublicFlow [0#5, 2#5, 10#5, 11#5] a.cpu b.cpu ∧
      a.cpu.reg 1#5 = b.cpu.reg 1#5)
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      (CtrCostedRun base profile envA.schedule 0 a.cpu events outA cost ∧
        a.platform.SystemExecution envA events outA) ∧
      (CtrCostedRun base profile envB.schedule 0 b.cpu events outB cost ∧
        b.platform.SystemExecution envB events outB) :=
  aes128_encrypt4.equal.instructionTiming a b envA envB same profile

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.X86_64 (ReportedAccess savedReg platformState)

example {base} (c : Encrypt4Invocation base) (round : Fin 11) (block : Fin 4) :
    blockInPlanes (encrypt4Keys c.cpu round) block =
      roundKey (Nr := 10) c.schedule round.val (by omega) :=
  c.represented round block

example : Stateless.Equal aes128_encrypt4.requirements := aes128_encrypt4.equal

example : encrypt4Budget = 83959 := by decide +kernel

example {base} (c : Encrypt4Invocation base) :
    encryptScheduleRegion c.cpu = ⟨c.cpu.regs.get .rdi, 704⟩ ∧
    encryptBufferRegion c.cpu = ⟨c.cpu.regs.get .rsi, 64⟩ ∧
    encryptStackRegion c.cpu = ⟨c.cpu.regs.get .rsp - 416#64, 424⟩ ∧
    encryptScratchRegion c.cpu = ⟨c.cpu.regs.get .rsp - 416#64, 416⟩ ∧
    linkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧
    (c.cpu.regs.get .rdi).toNat % 8 = 0 ∧ (c.cpu.regs.get .rsi).toNat % 8 = 0 ∧
    (c.cpu.regs.get .rsp).toNat % 16 = 8 ∧
    canonical (c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)) = true ∧ c.cpu.rip = base + 0x750#64 := by
  have baseAddress : (encryptStackRegion c.cpu).base = c.cpu.regs.get .rsp - 416#64 := by
    unfold encryptStackRegion encrypt4WorkTop Crypto.Poly1305.X86_64.callerStack
    simp only [BitVec.sub_sub]
    rfl
  refine ⟨rfl, rfl, ?_, ?_, rfl, c.scheduleAligned, c.bufferAligned, c.stackAligned, c.link, c.pc⟩
  · exact congrArg (fun address => Region.mk address 424) baseAddress
  · exact congrArg (fun address => Region.mk address 416) baseAddress

example {base} (c : Encrypt4Invocation base) (env : Crypto.X86_64.Environment (encrypt4Scope base c.cpu)) :
    ∃ out, CtrScheduledRun base c.authority env 0 c.cpu (encrypt4Events c.cpu) out ∧
      (encrypt4Events c.cpu).length ≤ 83959 ∧
      out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
      out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.ms = none ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      platformState out = platformState c.cpu ∧
      (∀ block : Fin 4,
        blockInWords (encryptReadPlanes out (c.cpu.regs.get .rsi)) block =
          EthLib.Cryptography.Aes.cipher 10 c.schedule (blockInWords (encryptReadPlanes c.cpu (c.cpu.regs.get .rsi)) block)) ∧
      (∀ p, (encrypt4Scope base c.cpu).protected p →
        ¬(⟨c.cpu.regs.get .rsp - 416#64, 416⟩ : Region).Contains p →
        ¬(⟨c.cpu.regs.get .rsi, 64⟩ : Region).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
      ∀ e ∈ encrypt4Events c.cpu, CallAccess (encrypt4Scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := encrypt4_scheduled c env
  refine ⟨out, schedule, bound, result.status, result.stack, result.link, result.live, result.saved, result.platform,
    result.blocks, ?_, accesses⟩
  intro p owned away output
  apply result.frame p owned _ output
  simpa only [encryptScratchRegion, encryptStackRegion, encrypt4WorkTop, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub,
    show 48#64 + 8#64 + 360#64 = 416#64 from rfl] using away

example {base} (a b : Encrypt4Invocation base) (envA : Crypto.X86_64.Environment (encrypt4Scope base a.cpu))
    (envB : Crypto.X86_64.Environment (encrypt4Scope base b.cpu))
    (same : PublicRegisters [.rsp, .rdi, .rsi] a.cpu b.cpu ∧
      a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp))
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      CtrCostedRun base a.authority profile envA 0 a.cpu events outA cost ∧
      CtrCostedRun base b.authority profile envB 0 b.cpu events outB cost :=
  aes128_encrypt4.equal.instructionTiming a b envA envB same profile

end Crypto.AES128CTR.X86_64

open Lean Elab Command in
run_cmd Crypto.SailClaimAudit.checkRegistered #[``Crypto.AES128CTR.RISCV64.aes128_encrypt4.equal] 1
