import Proofs.KzgVerifyCellKzgProofBatchEqual

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch
open Crypto.Baseline
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.Reference.KzgCellIndices (indexValue)

example (v : Input) : reference v =
    BatchResult.run v.capacity (BatchResult.required v.commitments.size) (fun _ =>
      EthLib.Cryptography.Kzg.verifyCellKzgProofBatch v.setup v.commitments
        (v.indices.map indexValue).toArray v.cells v.proofs) := rfl

namespace ARM64
open Native Entrance
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.ARM64.Imported (InstructionObservation)

example : Stateless.Equal specification.requirements := kzg_verify_cell_kzg_proof_batch.equal
variable {base : Address} (c d : Call base) (out : Crypto.ARM64.CallFrame.State)

example : c.cpu.pc = base ∧
    (Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls.program .verify base).CodeLoaded c.cpu.mem := c.code

example : Entry c.info.layout c.info.arg c.cpu := c.entry.plan.resources.screen.entry

example : (stack c.cpu).size = 4096 := rfl

example : specification.stepBound c =
    Validation.limit c.info.image c.info.program.place c.info.layout c.info.arg c.cpu := rfl

example : specification.samePublic c d ↔
    c.info = d.info ∧ c.cpu.sp = d.cpu.sp ∧ c.cpu.readReg64 .lr = d.cpu.readReg64 .lr := Iff.rfl

example (env : c.Environment) (log : List InstructionObservation)
    (h : specification.scheduled c env log out) :
    Scheduled c.info.program (Callee c.info.program c.info.image) env 0 ⟨c.cpu,c.fpcr⟩ log out := h

example (h : specification.result c out) :
    out.cpu.readReg64 .x0 = (reference c.info.arg).1 ∧
    (out.cpu.readReg64 .x0 = 1 ↔ c.info.arg.capacity < BatchResult.required c.info.arg.commitments.size) :=
  ⟨h.post.answer.code,h.post.answer.capacity⟩

example (h : specification.result c out) :
    Publication c.info.layout c.info.arg c.cpu.mem out.cpu.mem (out.cpu.readReg64 .x0) :=
  h.post.answer

example (h : specification.result c out) :
    (∀ b, (reference c.info.arg).2 = some b →
      out.cpu.mem.read64 c.info.layout.result = if b then 1 else 0) ∧
    ((reference c.info.arg).2 = none → Unchanged c.cpu.mem out.cpu.mem c.info.layout.out) ∧
    (∀ j, Unchanged c.cpu.mem out.cpu.mem (c.info.layout.source j)) :=
  ⟨h.post.answer.value,h.post.answer.rollback,h.post.answer.inputs⟩

end ARM64

namespace X86_64
open Native Entrance
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.X86_64 (Event byteView)

example : Stateless.Equal (@specification ⟨false⟩).requirements := kzg_verify_cell_kzg_proof_batch.equal
example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.kzg_verify_cell_kzg_proof_batch.equal

variable [FeatureProfile]
variable {base : Address} (c d : Call base) (out : Cpu)

example : c.cpu.rip = base ∧
    Crypto.X86_64.FieldReplay.loaded (Calls.bytes FeatureProfile.accelerated .verify) base c.cpu := c.code

example : Entry c.info.layout c.info.arg c.cpu := c.entry.plan.resources.screen.entry

example : (stack c.cpu).size + 8 = 3952 := rfl

example : specification.stepBound c =
    Validation.limit c.info.image c.info.program.place c.info.arg := rfl

example : specification.samePublic c d ↔
    c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp ∧
    c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp) := Iff.rfl

example (env : c.Environment) (log : List Event)
    (h : specification.scheduled c env log out) :
    Scheduled c.info.program (Callee c.info.program c.info.image) env 0 c.cpu log out := h

example (h : specification.result c out) :
    out.regs.get .rax = (reference c.info.arg).1 ∧
    (out.regs.get .rax = 1 ↔ c.info.arg.capacity < BatchResult.required c.info.arg.commitments.size) :=
  ⟨h.post.answer.code,h.post.answer.capacity⟩

example (h : specification.result c out) :
    Publication c.info.layout c.info.arg (byteView c.cpu.mem) (byteView out.mem) (out.regs.get .rax) :=
  h.post.answer

example (h : specification.result c out) :
    (∀ b, (reference c.info.arg).2 = some b →
      (byteView out.mem).read64 c.info.layout.result = if b then 1 else 0) ∧
    ((reference c.info.arg).2 = none → Unchanged (byteView c.cpu.mem) (byteView out.mem) c.info.layout.out) ∧
    (∀ j, Unchanged (byteView c.cpu.mem) (byteView out.mem) (c.info.layout.source j)) :=
  ⟨h.post.answer.value,h.post.answer.rollback,h.post.answer.inputs⟩

end X86_64

namespace RISCV64
open Native Entrance
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents)

example : Stateless.Equal specification.requirements := kzg_verify_cell_kzg_proof_batch.equal
variable {base : Address} (c d : Call base) (out : CPU)

example : c.cpu.pc = base ∧
    Placed.Installed .verify base c.cpu := c.code

example : Entry c.info.layout c.info.arg c.cpu := c.entry.plan.resources.screen.entry

example : (stack c.cpu).size = 4064 := rfl

example : specification.stepBound c =
    Validation.limit c.info.program.place c.info.arg := rfl

example : specification.samePublic c d ↔
    c.info = d.info ∧ c.cpu.reg 2 = d.cpu.reg 2 ∧ c.cpu.reg 1 = d.cpu.reg 1 := Iff.rfl

example (env : c.Environment) (log : List (List Observation))
    (h : specification.scheduled c env log out) :
    ∃ last, Scheduled c.info.program (Callee c.info.program c.info.image) env.toAmbient 0 env.machine c.cpu log last out ∧
    StateAgrees last out ∧ SystemRegistersAgree env.machine last := h

example (h : specification.result c out) :
    out.reg 10 = (reference c.info.arg).1 ∧
    (out.reg 10 = 1 ↔ c.info.arg.capacity < BatchResult.required c.info.arg.commitments.size) :=
  ⟨h.post.answer.code,h.post.answer.capacity⟩

example (h : specification.result c out) :
    Publication c.info.layout c.info.arg c.cpu.mem out.mem (out.reg 10) :=
  h.post.answer

example (h : specification.result c out) :
    (∀ b, (reference c.info.arg).2 = some b →
      out.mem.read64 c.info.layout.result = if b then 1 else 0) ∧
    ((reference c.info.arg).2 = none → Unchanged c.cpu.mem out.mem c.info.layout.out) ∧
    (∀ j, Unchanged c.cpu.mem out.mem (c.info.layout.source j)) :=
  ⟨h.post.answer.value,h.post.answer.rollback,h.post.answer.inputs⟩

end RISCV64

end Crypto.Kzg.VerifyCellKzgProofBatch
