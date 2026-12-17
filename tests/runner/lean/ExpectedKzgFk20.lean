import Proofs.KzgFk20Equal
import Proofs.KzgFk20.ARMFPCR

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

open Crypto.Kzg.Fk20
open EthLib.Cryptography.Kzg (TrustedSetup computeCellsAndKzgProofsPolynomialcoeff)
open EthLib.Cryptography.Bls (Fr)

example (st : TrustedSetup) (x : Vector Fr 4096) :
    reference st x = computeCellsAndKzgProofsPolynomialcoeff st x.toArray := rfl

namespace Crypto.Kzg.Fk20.ARM64

example : Crypto.Baseline.Stateless.Equal kzg_fk20.requirements := kzg_fk20.equal

example {base} (c : Call base) : c.world.frame.area.bytes = 2464 := by
  rw [c.resources.start.frame]
  rfl

example {base} (c : Call base) : c.world.req = request c.cpu := c.resources.start.request

example {base} (c : Call base) : specification.stepBound c = 142275564100 := by
  change Session.instructionBound = _
  decide +kernel

example {base} (c : Call base) (env : c.Environment) (es : Events) (out : Arm64.State)
    (run : specification.scheduled c env es out) :
    ∃ front tail u, es = front ++ tail ∧
      Session.Started c.rom c.world c.side c.setup c.cpu env front u ∧
      c.world.FinalPath c.side env front.length u tail out := run

example {base} (c : Call base) (out : Arm64.State) (h : specification.result c out) :
    computeCellsAndKzgProofsPolynomialcoeff c.setup (c.world.req.coefficients (view c.cpu)).toArray =
      .ok (Crypto.Kzg.ExtendedCells.readCells c.world.req.output (view out), readProofs c.world.req.out (view out)) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp := ⟨h.output,h.pc,h.stack⟩

end Crypto.Kzg.Fk20.ARM64

namespace Crypto.Kzg.Fk20.X86_64

example : Crypto.Baseline.Stateless.Equal kzg_fk20.requirements := kzg_fk20.equal

example {base} (c : Call base) : c.world.frame.area.bytes = 2352 := by
  rw [c.resources.start.frame]
  rfl

example {base} (c : Call base) : c.world.req = request c.cpu := c.resources.start.request

example {base} (c : Call base) : specification.stepBound c = 314119164200 := by
  change Session.instructionBound = _
  decide +kernel

example {base} (c : Call base) (env : c.Environment) (es : Events) (out : X86.Cpu)
    (run : specification.scheduled c env es out) :
    ∃ front tail u, es = front ++ tail ∧
      Session.Started c.rom c.world c.side c.setup c.cpu env front u ∧
      c.world.FinalPath c.side env front.length u tail out := run

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    computeCellsAndKzgProofsPolynomialcoeff c.setup (c.world.req.coefficients (view c.cpu)).toArray =
      .ok (Crypto.Kzg.ExtendedCells.readCells c.world.req.output (view out), readProofs c.world.req.out (view out)) ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧ out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 := ⟨h.output,h.pc,h.stack⟩

end Crypto.Kzg.Fk20.X86_64

namespace Crypto.Kzg.Fk20.RISCV64

example : Crypto.Baseline.Stateless.Equal kzg_fk20.requirements := kzg_fk20.equal

example {base} (c : Call base) : c.world.frame.area.bytes = 2592 := by
  rw [c.resources.start.frame]
  rfl

example {base} (c : Call base) : c.world.req = request c.cpu := c.resources.start.request

example {base} (c : Call base) : specification.stepBound c = 269647330768 := by
  change Session.instructionBound = _
  decide +kernel

example {base} (c : Call base) (env : c.Environment) (es : Events) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env es out) :
    ∃ front tail u j last, es = front ++ tail ∧
      Session.Started c.rom c.world c.side c.setup c.cpu env front j u ∧
      Session.FinalPath env.ambient front.length j u tail last out ∧
      Crypto.BlsClearCofactor.RISCV64.Retirement env.ambient.schedule 0 env.machine c.cpu es last out ∧
      Crypto.RISCV64.SailPort.StateAgrees last out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine last := run

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    computeCellsAndKzgProofsPolynomialcoeff c.setup (c.world.req.coefficients (view c.cpu)).toArray =
      .ok (Crypto.Kzg.ExtendedCells.readCells c.world.req.output (view out), readProofs c.world.req.out (view out)) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 := ⟨h.output,h.pc,h.stack⟩

end Crypto.Kzg.Fk20.RISCV64
