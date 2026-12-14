import Proofs.AES128Mix

open Crypto.Baseline Crypto.AES128CTR

set_option maxRecDepth 16384

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported

example : Stateless.Equal aes128_mix.requirements := aes128_mix.equal

example {base} (c : MixInvocation base) :
    mixDataRegion c.cpu = ⟨c.cpu.readReg64 .x0, 64⟩ ∧
    mixKeyRegion c.cpu = ⟨c.cpu.readReg64 .x1, 64⟩ ∧
    mixSelectorRegion c.cpu = ⟨c.cpu.readReg64 .x2, 8⟩ ∧
    mixScratchRegion c.cpu = ⟨c.cpu.sp - 64#64, 64⟩ ∧
    (c.cpu.readReg64 .x0).toNat % 8 = 0 ∧ (c.cpu.readReg64 .x1).toNat % 8 = 0 ∧
    (c.cpu.readReg64 .x2).toNat % 8 = 0 ∧ c.cpu.sp.toNat % 16 = 0 ∧
    (c.cpu.readReg64 .lr).toNat % 4 = 0 ∧ c.cpu.pc = base + 0x1000#64 :=
  ⟨rfl, rfl, rfl, rfl, c.dataAligned, c.keyAligned, c.selectorAligned, c.regions.aligned, c.linkAligned, c.pc⟩

example {base} (c : MixInvocation base) (env : c.Environment) :
    ∃ out, CtrSchedule base env 0 c.cpu (mixCallEvents c.cpu) out ∧
      BitsliceFramedSchedule base env 0 ⟨c.cpu, c.fpcr⟩ (mixCallEvents c.cpu) ⟨out, c.fpcr⟩ ∧
      (mixCallEvents c.cpu).length ≤ 359 ∧
      out.readReg64 .x0 = 0#64 ∧ out.sp = c.cpu.sp ∧ out.pc = c.cpu.readReg64 .lr ∧
      out.status = .Running ∧ RegisterFrame nativeSaved c.cpu out ∧
      (∀ block : Fin 4, blockInPlanes (planeFrom out (c.cpu.readReg64 .x0)) block =
        Crypto.Reference.aes128Mix (blockInPlanes (planeFrom c.cpu (c.cpu.readReg64 .x0)) block)
          (blockInPlanes (planeFrom c.cpu (c.cpu.readReg64 .x1)) block)
          (c.cpu.mem.read64 (c.cpu.readReg64 .x2) != 0#64)) ∧
      (∀ p, (mixScope base c.cpu).protected p →
        ¬(⟨c.cpu.sp - 64#64, 64⟩ : Region).Contains p →
        ¬(⟨c.cpu.readReg64 .x0, 64⟩ : Region).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ mixCallEvents c.cpu, CallAccess (mixScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := mix_scheduled c env
  exact ⟨out, schedule, schedule.bitslice_framed c.fpcr, bound, result.status, result.abi.stack,
    result.abi.pc, result.abi.live, result.registers, result.blocks, result.frame, accesses⟩

example {base} (a b : MixInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : PublicRegisters [0#5, 1#5, 2#5, 30#5] a.cpu b.cpu ∧
      a.cpu.mem.read64 (a.cpu.readReg64 .x2) = b.cpu.mem.read64 (b.cpu.readReg64 .x2))
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      (CtrCostedRun base profile envA 0 a.cpu events outA cost ∧
        BitsliceFramedSchedule base envA 0 ⟨a.cpu, a.fpcr⟩ events ⟨outA, a.fpcr⟩) ∧
      (CtrCostedRun base profile envB 0 b.cpu events outB cost ∧
        BitsliceFramedSchedule base envB 0 ⟨b.cpu, b.fpcr⟩ events ⟨outB, b.fpcr⟩) := by
  obtain ⟨left, right, events, cost, one, two⟩ := aes128_mix.equal.instructionTiming a b envA envB same profile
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

example : Stateless.Equal aes128_mix.requirements := aes128_mix.equal

example {base} (c : MixInvocation base) :
    mixDataRegion c.cpu = ⟨c.cpu.reg 10#5, 64⟩ ∧ mixKeyRegion c.cpu = ⟨c.cpu.reg 11#5, 64⟩ ∧
    mixSelectorRegion c.cpu = ⟨c.cpu.reg 12#5, 8⟩ ∧
    mixFrameRegion c.cpu = ⟨c.cpu.reg 2#5 - 112#64, 112⟩ ∧
    (c.cpu.reg 10#5).toNat % 8 = 0 ∧ (c.cpu.reg 11#5).toNat % 8 = 0 ∧
    (c.cpu.reg 12#5).toNat % 8 = 0 ∧ (c.cpu.reg 2#5).toNat % 16 = 0 ∧
    (c.cpu.reg 1#5).toNat % 2 = 0 ∧ c.cpu.pc = base + 0x1360#64 :=
  ⟨rfl, rfl, rfl, rfl, c.dataAligned, c.keyAligned, c.selectorAligned, c.stackAligned, c.link, c.pc⟩

open Crypto.RISCV64.SailPort in
example {base} (c : MixInvocation base) (env : c.Environment) {events out}
    (ran : c.platform.SystemExecution env events out) :
    ∃ final,
      OpSchedule aesInstruction Op.width Op.step Op.accesses env.schedule
        0 c.platform.machine c.cpu events final out ∧
      RegistersAgree final out ∧ RAMAgrees out.mem final ∧
      ∀ r, IsSystemRegister r → final.regs.get? r = c.platform.machine.regs.get? r := by
  obtain ⟨final, steps, state, system⟩ := ran
  exact ⟨final, steps, state.regs, state.ram, system⟩

example {base} (c : MixInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 c.cpu (mixCallEvents c.cpu) out ∧
      c.platform.SystemExecution env (mixCallEvents c.cpu) out ∧
      (mixCallEvents c.cpu).length ≤ 532 ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧ out.pc = c.cpu.reg 1#5 ∧
      (∀ i : Fin 6, out.reg (mixSavedRegister i) = c.cpu.reg (mixSavedRegister i)) ∧
      (∀ i : Fin 6, out.reg (mixUntouchedSaved i) = c.cpu.reg (mixUntouchedSaved i)) ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
      (∀ block : Fin 4,
        blockInPlanes (fun i => out.mem.read64 (c.cpu.reg 10#5 + BitVec.ofNat 64 (8 * i.val))) block =
          Crypto.Reference.aes128Mix
            (blockInPlanes (fun i => c.cpu.mem.read64 (c.cpu.reg 10#5 + BitVec.ofNat 64 (8 * i.val))) block)
            (blockInPlanes (fun i => c.cpu.mem.read64 (c.cpu.reg 11#5 + BitVec.ofNat 64 (8 * i.val))) block)
            (c.cpu.mem.read64 (c.cpu.reg 12#5) != 0#64)) ∧
      (∀ p, (mixScope base c.cpu).protected p →
        ¬(⟨c.cpu.reg 2#5 - 112#64, 112⟩ : Region).Contains p →
        ¬(⟨c.cpu.reg 10#5, 64⟩ : Region).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ mixCallEvents c.cpu, ∀ a ∈ e, CallAccess (mixScope base c.cpu) (memoryEvent a) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := mix_scheduled c env
  exact ⟨out, schedule, mix_sail_execution c env schedule accesses, bound, result.status, result.stack,
    result.link, result.saved, result.untouched, result.platform _ (.inl rfl), result.platform _ (.inr rfl),
    result.blocks, result.frame, accesses⟩

example {base} (a b : MixInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : Crypto.Poly1305.RISCV64.PublicFlow mixPublicRegisters a.cpu b.cpu ∧
      a.cpu.mem.read64 (a.cpu.reg 12#5) = b.cpu.mem.read64 (b.cpu.reg 12#5))
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      (CtrCostedRun base profile envA.schedule 0 a.cpu events outA cost ∧
        a.platform.SystemExecution envA events outA) ∧
      (CtrCostedRun base profile envB.schedule 0 b.cpu events outB cost ∧
        b.platform.SystemExecution envB events outB) :=
  aes128_mix.equal.instructionTiming a b envA envB same profile

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.X86_64 (ReportedAccess savedReg platformState)

example : Stateless.Equal aes128_mix.requirements := aes128_mix.equal

example {base} (c : MixInvocation base) :
    mixDataRegion c.cpu = ⟨c.cpu.regs.get .rdi, 64⟩ ∧ mixKeyRegion c.cpu = ⟨c.cpu.regs.get .rsi, 64⟩ ∧
    mixSelectorRegion c.cpu = ⟨c.cpu.regs.get .rdx, 8⟩ ∧
    mixFrameRegion c.cpu = ⟨c.cpu.regs.get .rsp - 72#64, 72⟩ ∧ linkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧
    (c.cpu.regs.get .rdi).toNat % 8 = 0 ∧ (c.cpu.regs.get .rsi).toNat % 8 = 0 ∧
    (c.cpu.regs.get .rdx).toNat % 8 = 0 ∧ (c.cpu.regs.get .rsp).toNat % 16 = 8 ∧
    canonical (c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)) = true ∧ c.cpu.rip = base + 0x1660#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, c.dataAligned, c.keyAligned, c.selectorAligned, c.stackAlign, c.returnTarget, c.pc⟩

example {base} (c : MixInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base c.authority env 0 c.cpu (mixCallEvents c.cpu) out ∧
      (mixCallEvents c.cpu).length ≤ 509 ∧
      out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
      out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.ms = none ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      platformState out = platformState c.cpu ∧
      (∀ block : Fin 4,
        blockInPlanes (fun i => out.mem.readSize .q (c.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * i.val))) block =
          Crypto.Reference.aes128Mix
            (blockInPlanes (readMixPlanes c.cpu .rdi) block)
            (blockInPlanes (readMixPlanes c.cpu .rsi) block)
            (c.cpu.mem.readSize .q (c.cpu.regs.get .rdx) != 0#64)) ∧
      (∀ p, (mixScope base c.cpu).protected p →
        ¬(⟨c.cpu.regs.get .rsp - 72#64, 64⟩ : Region).Contains p →
        ¬(⟨c.cpu.regs.get .rdi, 64⟩ : Region).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
      ∀ e ∈ mixCallEvents c.cpu, CallAccess (mixScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := mix_scheduled c env
  exact ⟨out, schedule, bound, result.status, result.stack, result.link, result.live, result.saved, result.platform,
    result.blocks, result.frame, accesses⟩

example {base} (a b : MixInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : PublicRegisters [.rdi, .rsp, .rdx, .rsi] a.cpu b.cpu ∧
      a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp) ∧
      a.cpu.mem.readSize .q (a.cpu.regs.get .rdx) = b.cpu.mem.readSize .q (b.cpu.regs.get .rdx))
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      CtrCostedRun base a.authority profile envA 0 a.cpu events outA cost ∧
      CtrCostedRun base b.authority profile envB 0 b.cpu events outB cost :=
  aes128_mix.equal.instructionTiming a b envA envB same profile

end Crypto.AES128CTR.X86_64

open Lean Elab Command in
run_cmd Crypto.SailClaimAudit.checkRegistered #[``Crypto.AES128CTR.RISCV64.aes128_mix.equal] 1
