import Proofs.AES128Bitslice

open Crypto.Baseline Crypto.AES128CTR

set_option maxRecDepth 16384
namespace Crypto.AES128CTR

example (words : Words) (block : Fin 4) :
    blockInPlanes (Crypto.Reference.aes128Bitslice false words) block = blockInWords words block ∧
    blockInWords (Crypto.Reference.aes128Bitslice true words) block = blockInPlanes words block :=
  ⟨bitslice_preserves_blocks words block, unbitslice_preserves_blocks words block⟩

end Crypto.AES128CTR

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported

example : Stateless.Equal aes128_bitslice.requirements := aes128_bitslice.equal

example {base} (c : BitsliceInvocation base) :
    bitsliceRegion c.cpu = ⟨c.cpu.readReg64 .x0, 64⟩ ∧
    bitsliceDirectionRegion c.cpu = ⟨c.cpu.readReg64 .x1, 8⟩ ∧
    (c.cpu.readReg64 .x0).toNat % 8 = 0 ∧ (c.cpu.readReg64 .x1).toNat % 8 = 0 ∧
    c.cpu.spAligned = true ∧ (c.cpu.readReg64 .lr).toNat % 4 = 0 ∧
    c.cpu.pc = base + 0x6a0#64 :=
  ⟨rfl, rfl, c.bufferAligned, c.directionAligned, c.stackAligned, c.returnAligned, c.pc⟩

example {base} (c : BitsliceInvocation base) (env : c.Environment) :
    ∃ out, CtrSchedule base env 0 c.cpu (bitsliceEvents c.cpu) out ∧
      BitsliceFramedSchedule base env 0 ⟨c.cpu, c.fpcr⟩ (bitsliceEvents c.cpu) ⟨out, c.fpcr⟩ ∧
      (bitsliceEvents c.cpu).length = 160 ∧
      out.readReg64 .x0 = 0#64 ∧ out.sp = c.cpu.sp ∧ out.pc = c.cpu.readReg64 .lr ∧
      out.status = .Running ∧ RegisterFrame nativeSaved c.cpu out ∧
      bitsliceWords out (c.cpu.readReg64 .x0) =
        Crypto.Reference.aes128Bitslice (c.cpu.mem.read64 (c.cpu.readReg64 .x1) != 0#64)
          (bitsliceWords c.cpu (c.cpu.readReg64 .x0)) ∧
      (∀ p, (bitsliceScope base c.cpu).protected p → ¬ (bitsliceRegion c.cpu).Contains p →
        out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ bitsliceEvents c.cpu, CallAccess (bitsliceScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, schedule, result, accesses⟩ := scheduled_bitslice c env
  exact ⟨out, schedule, schedule.bitslice_framed c.fpcr, bitslice_event_count c.cpu, result.status, result.stack, result.returns,
    result.running, result.registers, result.output, result.outside, accesses⟩

example {base} (a b : BitsliceInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu ∧
      a.cpu.mem.read64 (a.cpu.readReg64 .x1) = b.cpu.mem.read64 (b.cpu.readReg64 .x1))
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      (CtrCostedRun base profile envA 0 a.cpu events outA cost ∧
        BitsliceFramedSchedule base envA 0 ⟨a.cpu, a.fpcr⟩ events ⟨outA, a.fpcr⟩) ∧
      (CtrCostedRun base profile envB 0 b.cpu events outB cost ∧
        BitsliceFramedSchedule base envB 0 ⟨b.cpu, b.fpcr⟩ events ⟨outB, b.fpcr⟩) := by
  obtain ⟨left, right, events, cost, one, two⟩ :=
    aes128_bitslice.equal.instructionTiming a b envA envB same profile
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
open Crypto.HMACSHA256 (stackRegion)

example : Stateless.Equal aes128_bitslice.requirements := aes128_bitslice.equal

example {base} (c : BitsliceInvocation base) :
    (∀ i : Fin 8, laneAddress c.cpu i = c.cpu.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) ∧
    planeRegion (c.cpu.reg 10#5) = ⟨c.cpu.reg 10#5, 64⟩ ∧
    bitsliceDirectionRegion c.cpu = ⟨c.cpu.reg 11#5, 8⟩ ∧
    (c.cpu.reg 10#5).toNat % 8 = 0 ∧ (c.cpu.reg 11#5).toNat % 8 = 0 ∧
    stackRegion (c.cpu.reg 2#5) 16 = ⟨c.cpu.reg 2#5 - 16#64, 16⟩ ∧
    (c.cpu.reg 2#5).toNat % 16 = 0 ∧ (c.cpu.reg 1#5).toNat % 2 = 0 ∧
    c.cpu.pc = base + 0x9c0#64 :=
  ⟨fun _ => rfl, rfl, rfl, c.dataAligned, c.directionAligned, rfl, c.stackAligned, c.link, c.pc⟩

open Crypto.RISCV64.SailPort in
example {base} (c : BitsliceInvocation base) (env : c.Environment) {events out}
    (ran : c.platform.SystemExecution env events out) :
    ∃ final,
      OpSchedule aesInstruction Op.width Op.step Op.accesses env.schedule
        0 c.platform.machine c.cpu events final out ∧
      RegistersAgree final out ∧ RAMAgrees out.mem final ∧
      ∀ r, IsSystemRegister r → final.regs.get? r = c.platform.machine.regs.get? r := by
  obtain ⟨final, steps, state, system⟩ := ran
  exact ⟨final, steps, state.regs, state.ram, system⟩

example {base} (c : BitsliceInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 c.cpu (bitsliceEvents c.cpu) out ∧
      c.platform.SystemExecution env (bitsliceEvents c.cpu) out ∧
      (bitsliceEvents c.cpu).length ≤ 341 ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧ out.pc = c.cpu.reg 1#5 ∧
      out.reg 8#5 = c.cpu.reg 8#5 ∧ out.reg 9#5 = c.cpu.reg 9#5 ∧
      (∀ r ∈ bitsliceUntouched, out.reg r = c.cpu.reg r) ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
      bitsliceWords out (c.cpu.reg 10#5) =
        Crypto.Reference.aes128Bitslice (c.cpu.mem.read64 (c.cpu.reg 11#5) != 0#64)
          (bitsliceWords c.cpu (c.cpu.reg 10#5)) ∧
      (∀ p, (bitsliceScope base c.cpu).protected p →
        ¬(⟨c.cpu.reg 2#5 - 16#64, 16⟩ : Region).Contains p →
        ¬(⟨c.cpu.reg 10#5, 64⟩ : Region).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ bitsliceEvents c.cpu, ∀ a ∈ e, CallAccess (bitsliceScope base c.cpu) (memoryEvent a) := by
  obtain ⟨out, schedule, sail, bound, result, accesses⟩ := scheduled_bitslice c env
  exact ⟨out, schedule, sail, bound, result.status, result.stack, result.returns, result.saved0, result.saved1,
    result.saved, result.saved 3#5 (by decide), result.saved 4#5 (by decide), result.output, result.outside, accesses⟩

example {base} (a b : BitsliceInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : Crypto.Poly1305.RISCV64.PublicFlow bitslicePublicRegs a.cpu b.cpu ∧
      a.cpu.mem.read64 (a.cpu.reg 11#5) = b.cpu.mem.read64 (b.cpu.reg 11#5))
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      (CtrCostedRun base profile envA.schedule 0 a.cpu events outA cost ∧
        a.platform.SystemExecution envA events outA) ∧
      (CtrCostedRun base profile envB.schedule 0 b.cpu events outB cost ∧
        b.platform.SystemExecution envB events outB) :=
  aes128_bitslice.equal.instructionTiming a b envA envB same profile

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.X86_64 (ReportedAccess savedReg platformState)

example : Stateless.Equal aes128_bitslice.requirements := aes128_bitslice.equal

example {base} (c : BitsliceInvocation base) :
    bitsliceDataRegion c.cpu = ⟨c.cpu.regs.get .rdi, 64⟩ ∧
    bitsliceDirectionRegion c.cpu = ⟨c.cpu.regs.get .rsi, 8⟩ ∧
    (c.cpu.regs.get .rdi).toNat % 8 = 0 ∧ (c.cpu.regs.get .rsi).toNat % 8 = 0 ∧
    bitsliceFrameRegion c.cpu = ⟨c.cpu.regs.get .rsp - 32#64, 40⟩ ∧
    bitsliceScratchRegion c.cpu = ⟨c.cpu.regs.get .rsp - 32#64, 32⟩ ∧
    (c.cpu.regs.get .rsp).toNat % 16 = 8 ∧ canonical (c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)) = true ∧
    c.cpu.rip = base + 0x7e0#64 :=
  ⟨rfl, rfl, c.dataAligned, c.directionAligned, rfl, rfl, c.stackAligned, c.link, c.pc⟩

example {base} (c : BitsliceInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base c.authority env 0 c.cpu (bitsliceEvents c.cpu) out ∧
      (bitsliceEvents c.cpu).length ≤ 367 ∧
      out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
      out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.ms = none ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      platformState out = platformState c.cpu ∧
      bitsliceWords out (c.cpu.regs.get .rdi) =
        Crypto.Reference.aes128Bitslice (c.cpu.mem.readSize .q (c.cpu.regs.get .rsi) != 0#64)
          (bitsliceWords c.cpu (c.cpu.regs.get .rdi)) ∧
      (∀ p, (bitsliceScope base c.cpu).protected p →
        ¬(⟨c.cpu.regs.get .rdi, 64⟩ : Region).Contains p →
        ¬(⟨c.cpu.regs.get .rsp - 32#64, 32⟩ : Region).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
      ∀ e ∈ bitsliceEvents c.cpu, CallAccess (bitsliceScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := scheduled_bitslice c env
  exact ⟨out, schedule, bound, result.status, result.stack, result.returns, result.live, result.saved,
    result.platform, result.output, result.outside, accesses⟩

example {base} (a b : BitsliceInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : PublicRegisters bitslicePublicRegisters a.cpu b.cpu ∧
      a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp) ∧
      a.cpu.mem.readSize .q (a.cpu.regs.get .rsi) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsi))
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      CtrCostedRun base a.authority profile envA 0 a.cpu events outA cost ∧
      CtrCostedRun base b.authority profile envB 0 b.cpu events outB cost :=
  aes128_bitslice.equal.instructionTiming a b envA envB same profile

end Crypto.AES128CTR.X86_64

open Lean Elab Command in
run_cmd Crypto.SailClaimAudit.checkRegistered #[``Crypto.AES128CTR.RISCV64.aes128_bitslice.equal] 1
