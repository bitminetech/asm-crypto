import Proofs.AES128Expand

open Crypto.Baseline Crypto.AES128CTR
open EthLib.Cryptography.Aes (roundKey)

set_option maxRecDepth 16384

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported

example : Stateless.Equal aes128_expand.requirements := aes128_expand.equal

example : expandBudget = 62835 := by decide +kernel

example {base} (c : ExpandInvocation base) :
    expandCallKeyRegion c.cpu = ⟨c.cpu.readReg64 .x0, 16⟩ ∧
    expandDestinationRegion c.cpu = ⟨c.cpu.readReg64 .x1, 704⟩ ∧
    expandCallStackRegion c.cpu = ⟨c.cpu.sp - 624#64, 624⟩ ∧
    (c.cpu.readReg64 .x0).toNat % 8 = 0 ∧ (c.cpu.readReg64 .x1).toNat % 8 = 0 ∧
    c.cpu.sp.toNat % 16 = 0 ∧ (c.cpu.readReg64 .lr).toNat % 4 = 0 ∧
    c.cpu.pc = base + 0x3f0#64 :=
  ⟨rfl, rfl, rfl, c.keyAligned, c.outputAligned, c.regions.aligned, c.linkAligned, c.pc⟩

example {base} (c : ExpandInvocation base) (env : c.Environment) :
    ∃ out, CtrSchedule base env 0 c.cpu (expandEvents c.cpu) out ∧
      BitsliceFramedSchedule base env 0 ⟨c.cpu, c.fpcr⟩ (expandEvents c.cpu) ⟨out, c.fpcr⟩ ∧
      (expandEvents c.cpu).length ≤ 62835 ∧
      out.readReg64 .x0 = 0#64 ∧ out.sp = c.cpu.sp ∧ out.pc = c.cpu.readReg64 .lr ∧
      out.status = .Running ∧ RegisterFrame nativeSaved c.cpu out ∧
      (∀ (round : Fin 11) (block : Fin 4),
        blockInPlanes (subWordPlanes out (c.cpu.readReg64 .x1 + (BitVec.ofNat 64 round.val <<< 6))) block =
          roundKey (Nr := 10) (EthLib.Cryptography.Aes.keyExpansion 4 10 c.key) round.val (by omega)) ∧
      (∀ p, (expandScope base c.cpu).protected p →
        ¬(⟨c.cpu.sp - 624#64, 624⟩ : Region).Contains p →
        ¬(⟨c.cpu.readReg64 .x1, 704⟩ : Region).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ expandEvents c.cpu, CallAccess (expandScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := expand_scheduled c env
  exact ⟨out, schedule, schedule.bitslice_framed c.fpcr, bound, result.status, result.abi.stack,
    result.abi.pc, result.abi.running, result.platform, result.schedule, result.frame, accesses⟩

example {base} (a b : ExpandInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu)
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      (CtrCostedRun base profile envA 0 a.cpu events outA cost ∧
        BitsliceFramedSchedule base envA 0 ⟨a.cpu, a.fpcr⟩ events ⟨outA, a.fpcr⟩) ∧
      (CtrCostedRun base profile envB 0 b.cpu events outB cost ∧
        BitsliceFramedSchedule base envB 0 ⟨b.cpu, b.fpcr⟩ events ⟨outB, b.fpcr⟩) := by
  obtain ⟨left, right, events, cost, one, two⟩ := aes128_expand.equal.instructionTiming a b envA envB same profile
  have fpA := one.2.preservesFPCR
  have fpB := two.2.preservesFPCR
  cases left
  cases right
  cases fpA
  cases fpB
  exact ⟨_, _, events, cost, one, two⟩

example {base} (c : ExpandInvocation base) (out : Arm64.State) (result : ExpandResult c out)
    (round : Fin 11) (plane : Fin 8) (lane : Fin 64) :
    (subWordPlanes out (c.cpu.readReg64 .x1 + (BitVec.ofNat 64 round.val <<< 6)) plane).getLsbD lane.val =
      (schedulePlanes c.key round plane).getLsbD lane.val := by
  have equal : subWordPlanes out (c.cpu.readReg64 .x1 + (BitVec.ofNat 64 round.val <<< 6)) = schedulePlanes c.key round :=
    mix_blocks_determine_planes fun block => (result.schedule round block).trans
      (schedulePlanes_block c.key round block).symm
  rw [equal]

end Crypto.AES128CTR.ARM64

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (memoryEvent)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example : Stateless.Equal aes128_expand.requirements := aes128_expand.equal

example : expandBudget = 277810 := by decide +kernel

example {base} (c : ExpandInvocation base) :
    expandInputRegion c.cpu = ⟨c.cpu.reg 10#5, 16⟩ ∧
    expandScheduleRegion c.cpu = ⟨c.cpu.reg 11#5, 704⟩ ∧
    expandStackRegion c.cpu = ⟨c.cpu.reg 2#5 - 672#64, 672⟩ ∧
    (c.cpu.reg 10#5).toNat % 8 = 0 ∧ (c.cpu.reg 11#5).toNat % 8 = 0 ∧
    (c.cpu.reg 2#5).toNat % 16 = 0 ∧ (c.cpu.reg 1#5).toNat % 2 = 0 ∧
    c.cpu.pc = base + 0x600#64 :=
  ⟨rfl, rfl, rfl, c.regions.inputAligned, c.regions.scheduleAligned, c.regions.aligned, c.link, c.pc⟩

open Crypto.RISCV64.SailPort in
example {base} (c : ExpandInvocation base) (env : c.Environment) {events out}
    (ran : c.platform.SystemExecution env events out) :
    ∃ final,
      OpSchedule aesInstruction Op.width Op.step Op.accesses env.schedule
        0 c.platform.machine c.cpu events final out ∧
      RegistersAgree final out ∧ RAMAgrees out.mem final ∧
      ∀ r, IsSystemRegister r → final.regs.get? r = c.platform.machine.regs.get? r := by
  obtain ⟨final, steps, state, system⟩ := ran
  exact ⟨final, steps, state.regs, state.ram, system⟩

example {base} (c : ExpandInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 c.cpu (expandEvents c.cpu) out ∧
      c.platform.SystemExecution env (expandEvents c.cpu) out ∧
      (expandEvents c.cpu).length ≤ 277810 ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧ out.pc = c.cpu.reg 1#5 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
      (∀ (round : Fin 11) (block : Fin 4),
        blockInPlanes (readPlanesAt out (c.cpu.reg 11#5 + BitVec.ofNat 64 (64 * round.val))) block =
          roundKey (Nr := 10) (EthLib.Cryptography.Aes.keyExpansion 4 10 c.key) round.val (by omega)) ∧
      (∀ p, (expandScope base c.cpu).protected p →
        ¬(⟨c.cpu.reg 2#5 - 672#64, 672⟩ : Region).Contains p →
        ¬(⟨c.cpu.reg 11#5, 704⟩ : Region).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ expandEvents c.cpu, ∀ a ∈ e, CallAccess (expandScope base c.cpu) (memoryEvent a) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := expand_scheduled c env
  exact ⟨out, schedule, expand_sail_execution c env schedule accesses, bound, result.status, result.stack,
    result.link, result.saved, result.platform _ (.inl rfl), result.platform _ (.inr rfl),
    result.schedule, result.frame, accesses⟩

example {base} (a b : ExpandInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : Crypto.Poly1305.RISCV64.PublicFlow [0#5, 2#5, 10#5, 11#5] a.cpu b.cpu ∧
      a.cpu.reg 1#5 = b.cpu.reg 1#5)
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      (CtrCostedRun base profile envA.schedule 0 a.cpu events outA cost ∧
        a.platform.SystemExecution envA events outA) ∧
      (CtrCostedRun base profile envB.schedule 0 b.cpu events outB cost ∧
        b.platform.SystemExecution envB events outB) :=
  aes128_expand.equal.instructionTiming a b envA envB same profile

example {base} (c : ExpandInvocation base) (out : Crypto.RISCV64.CPU) (result : ExpandResult c out)
    (round : Fin 11) (plane : Fin 8) (lane : Fin 64) :
    (readPlanesAt out (c.cpu.reg 11#5 + BitVec.ofNat 64 (64 * round.val)) plane).getLsbD lane.val =
      (schedulePlanes c.key round plane).getLsbD lane.val := by
  have equal : readPlanesAt out (c.cpu.reg 11#5 + BitVec.ofNat 64 (64 * round.val)) = schedulePlanes c.key round :=
    mix_blocks_determine_planes fun block => (result.schedule round block).trans
      (schedulePlanes_block c.key round block).symm
  rw [equal]

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.X86_64 (ReportedAccess savedReg platformState)

example : Stateless.Equal aes128_expand.requirements := aes128_expand.equal

example : expandBudget = 346521 := by decide +kernel

example {base} (c : ExpandInvocation base) :
    expandKeyRegion c.cpu = ⟨c.cpu.regs.get .rdi, 16⟩ ∧
    expandScheduleRegion c.cpu = ⟨c.cpu.regs.get .rsi, 704⟩ ∧
    expandStackRegion c.cpu = ⟨c.cpu.regs.get .rsp - 656#64, 664⟩ ∧
    expandScratchRegion c.cpu = ⟨c.cpu.regs.get .rsp - 656#64, 656⟩ ∧
    linkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧
    (c.cpu.regs.get .rdi).toNat % 8 = 0 ∧ (c.cpu.regs.get .rsi).toNat % 8 = 0 ∧
    (c.cpu.regs.get .rsp).toNat % 16 = 8 ∧
    canonical (c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)) = true ∧ c.cpu.rip = base + 0x4e0#64 := by
  have baseAddress : (expandStackRegion c.cpu).base = c.cpu.regs.get .rsp - 656#64 := by
    unfold expandStackRegion expandStack Crypto.Poly1305.X86_64.callerStack
    simp only [BitVec.sub_sub]
    rfl
  refine ⟨rfl, rfl, ?_, ?_, rfl, c.keyAligned, c.outputAligned, c.stackAligned, c.link, c.pc⟩
  · exact congrArg (fun address => Region.mk address 664) baseAddress
  · exact congrArg (fun address => Region.mk address 656) baseAddress

example {base} (c : ExpandInvocation base) (env : Crypto.X86_64.Environment (expandScope base c.cpu)) :
    ∃ out, CtrScheduledRun base c.authority env 0 c.cpu (expandEvents c.cpu) out ∧
      (expandEvents c.cpu).length ≤ 346521 ∧
      out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
      out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.ms = none ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      platformState out = platformState c.cpu ∧
      (∀ (round : Fin 11) (block : Fin 4),
        blockInPlanes (encryptReadPlanes out (c.cpu.regs.get .rsi + BitVec.ofNat 64 (64 * round.val))) block =
          roundKey (Nr := 10) (EthLib.Cryptography.Aes.keyExpansion 4 10 c.key) round.val (by omega)) ∧
      (∀ p, (expandScope base c.cpu).protected p →
        ¬(⟨c.cpu.regs.get .rsp - 656#64, 656⟩ : Region).Contains p →
        ¬(⟨c.cpu.regs.get .rsi, 704⟩ : Region).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
      ∀ e ∈ expandEvents c.cpu, CallAccess (expandScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := expand_scheduled c env
  refine ⟨out, schedule, bound, result.status, result.stack, result.link, result.live, result.saved, result.platform,
    result.schedule, ?_, accesses⟩
  intro p owned away output
  apply result.frame p owned _ output
  simpa only [expandScratchRegion, expandStackRegion, expandStack, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub,
    show 48#64 + 248#64 + 360#64 = 656#64 from rfl] using away

example {base} (a b : ExpandInvocation base) (envA : Crypto.X86_64.Environment (expandScope base a.cpu))
    (envB : Crypto.X86_64.Environment (expandScope base b.cpu))
    (same : PublicRegisters [.rsp, .rdi, .rsi] a.cpu b.cpu ∧
      a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp))
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      CtrCostedRun base a.authority profile envA 0 a.cpu events outA cost ∧
      CtrCostedRun base b.authority profile envB 0 b.cpu events outB cost :=
  aes128_expand.equal.instructionTiming a b envA envB same profile

example {base} (c : ExpandInvocation base) (out : Cpu) (result : ExpandResult c out)
    (round : Fin 11) (plane : Fin 8) (lane : Fin 64) :
    (encryptReadPlanes out (c.cpu.regs.get .rsi + BitVec.ofNat 64 (64 * round.val)) plane).getLsbD lane.val =
      (schedulePlanes c.key round plane).getLsbD lane.val := by
  have equal : encryptReadPlanes out (c.cpu.regs.get .rsi + BitVec.ofNat 64 (64 * round.val)) = schedulePlanes c.key round :=
    mix_blocks_determine_planes fun block => (result.schedule round block).trans
      (schedulePlanes_block c.key round block).symm
  rw [equal]

end Crypto.AES128CTR.X86_64

open Lean Elab Command in
run_cmd Crypto.SailClaimAudit.checkRegistered #[``Crypto.AES128CTR.RISCV64.aes128_expand.equal] 1
