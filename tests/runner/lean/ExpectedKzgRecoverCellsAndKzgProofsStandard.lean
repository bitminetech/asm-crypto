import Proofs.KzgRecoverCellsAndKzgProofsEqual

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open Crypto.Baseline
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.Reference.KzgCellIndices (indexValue)

example (v : Input) : reference v =
    BatchResult.run v.capacity (BatchResult.required 0) (fun _ =>
      EthLib.Cryptography.Kzg.recoverCellsAndKzgProofs v.setup
        (v.indices.map indexValue).toArray v.cells) := rfl

namespace ARM64
open Native Entrance
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.ARM64.Imported (InstructionObservation)

example : Stateless.Equal specification.requirements := kzg_recover_cells_and_kzg_proofs.equal
variable {base : Address} (c d : Call base) (out : Crypto.ARM64.CallFrame.State)

example : c.cpu.pc = base ∧
    (Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls.program .recover base).CodeLoaded c.cpu.mem := c.code

example : Entry c.info.layout c.info.arg c.cpu := c.inputs

example : (stack c.cpu).size = 2560 := rfl

example : specification.stepBound c =
    Success.total c.info.arg := rfl

example : specification.samePublic c d ↔
    c.info = d.info ∧ c.cpu.sp = d.cpu.sp ∧ c.cpu.readReg64 .lr = d.cpu.readReg64 .lr := Iff.rfl

example (env : c.Environment) (log : List InstructionObservation)
    (h : specification.scheduled c env log out) :
    out.fpcr = c.fpcr ∧
    Executed (c.driver env) c.info.rom c.info.fk c.info.arg log out.cpu := h

example (h : specification.result c out) :
    out.cpu.readReg64 .x0 = (reference c.info.arg).1 ∧
    (out.cpu.readReg64 .x0 = 1 ↔ c.info.arg.capacity < BatchResult.required 0) :=
  ⟨h.post.status,h.post.capacity⟩

example (h : specification.result c out) :
    Rows.Rejected c.info.layout c.info.arg c.cpu out.cpu ∨
    Success.Result c.info.layout c.info.arg c.cpu out.cpu := h.post.outcome

example (h : specification.result c out) :
    (∀ j, Unchanged c.cpu.mem out.cpu.mem (c.info.layout.source j)) ∧
    ((reference c.info.arg = (out.cpu.readReg64 .x0,none) ∧
      Unchanged c.cpu.mem out.cpu.mem c.info.layout.output ∧
      Unchanged c.cpu.mem out.cpu.mem c.info.layout.out) ∨
     reference c.info.arg = (0,some (ExtendedCells.readCells c.info.layout.output out.cpu.mem,
       Fk20.readProofs c.info.layout.out out.cpu.mem))) := by
  rcases h.post.outcome with bad | ok
  · exact ⟨bad.inputs,.inl ⟨bad.ref,bad.cells,bad.proofs⟩⟩
  · exact ⟨ok.inputs,.inr ok.answer⟩

end ARM64

namespace X86_64
open Native Entrance
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.X86_64 (Event byteView)

example : Stateless.Equal (@specification ⟨false⟩).requirements := kzg_recover_cells_and_kzg_proofs.equal
example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.kzg_recover_cells_and_kzg_proofs.equal

variable [FeatureProfile]
variable {base : Address} (c d : Call base) (out : Cpu)

example : c.cpu.rip = base ∧
    Crypto.X86_64.FieldReplay.loaded (Calls.bytes FeatureProfile.accelerated .recover) base c.cpu := c.code

example : Entry c.info.layout c.info.arg c.cpu := c.inputs

example : (stack c.cpu).size + 8 = 2456 := rfl

example : specification.stepBound c =
    Success.total c.info.arg := rfl

example : specification.samePublic c d ↔
    c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp ∧
    c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp) := Iff.rfl

example (env : c.Environment) (log : List Event)
    (h : specification.scheduled c env log out) :
    Executed (c.driver env) c.info.rom c.info.fk c.info.arg log out := h

example (h : specification.result c out) :
    out.regs.get .rax = (reference c.info.arg).1 ∧
    (out.regs.get .rax = 1 ↔ c.info.arg.capacity < BatchResult.required 0) :=
  ⟨h.post.status,h.post.capacity⟩

example (h : specification.result c out) :
    Rows.Rejected c.info.layout c.info.arg c.cpu out ∨
    Success.Result c.info.layout c.info.arg c.cpu out := h.post.outcome

example (h : specification.result c out) :
    (∀ j, Unchanged (byteView c.cpu.mem) (byteView out.mem) (c.info.layout.source j)) ∧
    ((reference c.info.arg = (out.regs.get .rax,none) ∧
      Unchanged (byteView c.cpu.mem) (byteView out.mem) c.info.layout.output ∧
      Unchanged (byteView c.cpu.mem) (byteView out.mem) c.info.layout.out) ∨
     reference c.info.arg = (0,some (ExtendedCells.readCells c.info.layout.output (byteView out.mem),
       Fk20.readProofs c.info.layout.out (byteView out.mem)))) := by
  rcases h.post.outcome with bad | ok
  · exact ⟨bad.inputs,.inl ⟨bad.ref,bad.cells,bad.proofs⟩⟩
  · exact ⟨ok.inputs,.inr ok.answer⟩

end X86_64

namespace RISCV64
open Native Entrance
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents)

example : Stateless.Equal specification.requirements := kzg_recover_cells_and_kzg_proofs.equal
variable {base : Address} (c d : Call base) (out : CPU)

example : c.cpu.pc = base ∧
    Placed.Installed .recover base c.cpu := c.code

example : Entry c.info.layout c.info.arg c.cpu := c.inputs

example : (stack c.cpu).size = 2720 := rfl

example : specification.stepBound c =
    Success.total c.info.arg := rfl

example : specification.samePublic c d ↔
    c.info = d.info ∧ c.cpu.reg 2 = d.cpu.reg 2 ∧ c.cpu.reg 1 = d.cpu.reg 1 := Iff.rfl

example (env : c.Environment) (log : List (List Observation))
    (h : specification.scheduled c env log out) :
    ∃ ops, log = nativeEvents ops ∧
    Executed (c.driver env) c.info.rom c.info.fk c.info.arg ops out := h

example (h : specification.result c out) :
    out.reg 10 = (reference c.info.arg).1 ∧
    (out.reg 10 = 1 ↔ c.info.arg.capacity < BatchResult.required 0) :=
  ⟨h.post.status,h.post.capacity⟩

example (h : specification.result c out) :
    Rows.Rejected c.info.layout c.info.arg c.cpu out ∨
    Success.Result c.info.layout c.info.arg c.cpu out := h.post.outcome

example (h : specification.result c out) :
    (∀ j, Unchanged c.cpu.mem out.mem (c.info.layout.source j)) ∧
    ((reference c.info.arg = (out.reg 10,none) ∧
      Unchanged c.cpu.mem out.mem c.info.layout.output ∧
      Unchanged c.cpu.mem out.mem c.info.layout.out) ∨
     reference c.info.arg = (0,some (ExtendedCells.readCells c.info.layout.output out.mem,
       Fk20.readProofs c.info.layout.out out.mem))) := by
  rcases h.post.outcome with bad | ok
  · exact ⟨bad.inputs,.inl ⟨bad.ref,bad.cells,bad.proofs⟩⟩
  · exact ⟨ok.inputs,.inr ok.answer⟩

end RISCV64

end Crypto.Kzg.RecoverCellsAndKzgProofs
