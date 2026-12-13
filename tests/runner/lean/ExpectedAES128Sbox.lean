import Proofs.AES128Sbox

open Crypto.Baseline Crypto.AES128CTR

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported

example : Stateless.Equal aes128_sbox.requirements := aes128_sbox.equal

example {base} (c : SboxInvocation base) (env : c.Environment) :
    ∃ out, CtrSchedule base env 0 c.cpu (sboxEvents c.cpu) out ∧
      SboxFramedSchedule base env 0 ⟨c.cpu, c.fpcr⟩ (sboxEvents c.cpu) ⟨out, c.fpcr⟩ ∧
      (sboxEvents c.cpu).length ≤ 1175 ∧
      out.readReg64 .x0 = 0#64 ∧ out.sp = c.cpu.sp ∧ out.pc = c.cpu.readReg64 .lr ∧
      out.status = .Running ∧ RegisterFrame nativeSaved c.cpu out ∧
      (∀ i : Fin 64, sboxLanes (readPlanes out.mem (sboxBuffer c.cpu)) i =
        EthLib.Cryptography.Aes.sbox (sboxLanes (readPlanes c.cpu.mem (sboxBuffer c.cpu)) i)) ∧
      (∀ p, (sboxScope base c.cpu).protected p → ¬ (sboxStackRegion c.cpu).Contains p →
        ¬ (sboxDataRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ sboxEvents c.cpu, CallAccess (sboxScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, schedule, result, accesses⟩ := sbox_scheduled c env
  exact ⟨out, schedule, schedule.sbox_framed c.fpcr, by rw [sbox_event_count]; decide +kernel,
    result.status, result.stack, result.returns, result.live, result.registers,
    fun i => congrFun result.output i, result.frame, accesses⟩

example {base} (a b : SboxInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : PublicRegisters [0#5, 30#5] a.cpu b.cpu) (profile : TimingProfile) :
    ∃ outA outB events cost,
      (CtrCostedRun base profile envA 0 a.cpu events outA cost ∧
        SboxFramedSchedule base envA 0 ⟨a.cpu, a.fpcr⟩ events ⟨outA, a.fpcr⟩) ∧
      (CtrCostedRun base profile envB 0 b.cpu events outB cost ∧
        SboxFramedSchedule base envB 0 ⟨b.cpu, b.fpcr⟩ events ⟨outB, b.fpcr⟩) := by
  obtain ⟨left, right, events, cost, one, two⟩ :=
    aes128_sbox.equal.instructionTiming a b envA envB same profile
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

example : Stateless.Equal aes128_sbox.requirements := aes128_sbox.equal

example {base} (c : SboxInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 c.cpu (sboxEvents c.cpu) out ∧
      c.platform.SystemExecution env (sboxEvents c.cpu) out ∧
      (sboxEvents c.cpu).length ≤ 6122 ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧ out.pc = c.cpu.reg 1#5 ∧
      (∀ i : Fin 8, out.reg (inputReg i) = c.cpu.reg (inputReg i)) ∧
      (∀ r ∈ sboxUntouched, out.reg r = c.cpu.reg r) ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
      (∀ i : Fin 64, sboxLanes (fun j => out.mem.read64 (laneAddress c.cpu j)) i =
        EthLib.Cryptography.Aes.sbox (sboxLanes (sourcePlanes c.cpu) i)) ∧
      (∀ p, (sboxScope base c.cpu).protected p → ¬ (sboxStackRegion c.cpu).Contains p →
        ¬ (sboxDataRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ sboxEvents c.cpu, ∀ a ∈ e, CallAccess (sboxScope base c.cpu) (memoryEvent a) := by
  obtain ⟨out, schedule, sail, bound, result, accesses⟩ := sbox_scheduled c env
  exact ⟨out, schedule, sail, bound, result.status, result.stack, result.returns,
    result.saved, result.untouched, result.platform 3#5 (.inl rfl), result.platform 4#5 (.inr rfl),
    fun i => congrFun result.output i, result.frame, accesses⟩

example {base} (a b : SboxInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : Crypto.Poly1305.RISCV64.PublicFlow sboxPublicRegisters a.cpu b.cpu)
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      (CtrCostedRun base profile envA.schedule 0 a.cpu events outA cost ∧
        a.platform.SystemExecution envA events outA) ∧
      (CtrCostedRun base profile envB.schedule 0 b.cpu events outB cost ∧
        b.platform.SystemExecution envB events outB) :=
  aes128_sbox.equal.instructionTiming a b envA envB same profile

end Crypto.AES128CTR.RISCV64

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.X86_64 (ReportedAccess savedReg platformState)

example : Stateless.Equal aes128_sbox.requirements := aes128_sbox.equal

example {base} (c : SboxInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base c.authority env 0 c.cpu (sboxEvents c.cpu) out ∧
      (sboxEvents c.cpu).length ≤ 7792 ∧
      out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
      out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.ms = none ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      platformState out = platformState c.cpu ∧
      (∀ i : Fin 64, sboxLanes (fun j => out.mem.readSize .q (laneAddress (c.cpu.regs.get .rdi) j)) i =
        EthLib.Cryptography.Aes.sbox (sboxLanes (sourcePlanes c.cpu) i)) ∧
      (∀ p, (sboxScope base c.cpu).protected p → 352 ≤ (p - sboxStack c.cpu).toNat →
        ¬ (planeRegion (c.cpu.regs.get .rdi)).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
      ∀ e ∈ sboxEvents c.cpu, CallAccess (sboxScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, schedule, bound, result, accesses⟩ := sbox_scheduled c env
  exact ⟨out, schedule, bound, result.status, result.stack, result.returns, result.live,
    result.saved, result.platform, fun i => congrFun result.output i, result.frame, accesses⟩

example {base} (a b : SboxInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : PublicRegisters [.rsp, .rdi] a.cpu b.cpu ∧
      a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp))
    (profile : TimingProfile) :
    ∃ outA outB events cost,
      CtrCostedRun base a.authority profile envA 0 a.cpu events outA cost ∧
      CtrCostedRun base b.authority profile envB 0 b.cpu events outB cost :=
  aes128_sbox.equal.instructionTiming a b envA envB same profile

end Crypto.AES128CTR.X86_64

open Lean Elab Command in
run_cmd Crypto.SailClaimAudit.checkRegistered #[  ``Crypto.AES128CTR.RISCV64.aes128_sbox.equal] 1
