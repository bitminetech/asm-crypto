import Proofs.KzgExtendedCellsEqual
import Proofs.KzgExtendedCells.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open Crypto.Kzg.ExtendedCells
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.RootsOfUnity (Prefix)
open EthLib.Cryptography.Kzg (extendedEvaluations cellsOfExtendedEvaluations)

example (input : List Nat) :
    reference input = cellsOfExtendedEvaluations (extendedEvaluations (input.map decodeValue).toArray) := rfl

namespace Crypto.Kzg.ExtendedCells.ARM64

example : Crypto.Baseline.Stateless.Equal (kzg_extended_cells.requirements) := kzg_extended_cells.equal
example : stepBound = 140106923 := by decide +kernel

example (s : Arm64.State) : (frame s).bytes = 464 := rfl

example {base} (s out : Arm64.State) (r : Result base s out) :
    out.readReg64 .x0 = 0 ∧
    readCells (output s) out.mem = reference (words (coeff s) s.mem 0 4096) ∧
    words (poly s) out.mem 0 8192 = (evaluations (words (coeff s) s.mem 0 4096)).toList.map encodeValue ∧
    Prefix out.mem (table s).base 8192 8192 ∧
    out.pc = s.readReg64 .lr :=
  ⟨r.status, r.value.bytes, r.value.evaluations, r.value.roots, r.returns⟩

end Crypto.Kzg.ExtendedCells.ARM64

namespace Crypto.Kzg.ExtendedCells.X86_64

example : Crypto.Baseline.Stateless.Equal (kzg_extended_cells.requirements .baseline) := kzg_extended_cells.equal .baseline
example : stepBound = 176075193 := by decide +kernel
example : Crypto.Baseline.Stateless.Equal (kzg_extended_cells.requirements .sha) := kzg_extended_cells.equal .sha
example : stepBound = 176075193 := by decide +kernel

example (s : X86.Cpu) : (frame s).bytes + 8 = 400 := rfl

example {profile base} (s out : X86.Cpu) (r : Result profile base s out) :
    out.regs.get .rax = 0 ∧
    readCells (output s) (Crypto.X86_64.byteView out.mem) = reference (words (coeff s) (Crypto.X86_64.byteView s.mem) 0 4096) ∧
    words (poly s) (Crypto.X86_64.byteView out.mem) 0 8192 = (evaluations (words (coeff s) (Crypto.X86_64.byteView s.mem) 0 4096)).toList.map encodeValue ∧
    Prefix (Crypto.X86_64.byteView out.mem) (table s).base 8192 8192 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.status, r.value.bytes, r.value.evaluations, r.value.roots, r.link, r.stack⟩

end Crypto.Kzg.ExtendedCells.X86_64

namespace Crypto.Kzg.ExtendedCells.RISCV64

example : Crypto.Baseline.Stateless.Equal (kzg_extended_cells.requirements) := kzg_extended_cells.equal
example : stepBound = 259053598 := by decide +kernel

example (s : Crypto.RISCV64.CPU) : (frame s).bytes = 592 := rfl

example {base} (s out : Crypto.RISCV64.CPU) (r : Result base s out) :
    out.reg 10#5 = 0 ∧
    readCells (output s) out.mem = reference (words (coeff s) s.mem 0 4096) ∧
    words (poly s) out.mem 0 8192 = (evaluations (words (coeff s) s.mem 0 4096)).toList.map encodeValue ∧
    Prefix out.mem (table s).base 8192 8192 ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.status, r.value.bytes, r.value.evaluations, r.value.roots, r.link, r.stack⟩

example {base} (c : Call base) (env : Environment base c.cpu) (es : List (List Crypto.RISCV64.Access))
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c env es out) :
    SailExecution c env es out := h

end Crypto.Kzg.ExtendedCells.RISCV64
