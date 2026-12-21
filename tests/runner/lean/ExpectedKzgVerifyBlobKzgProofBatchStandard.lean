import Proofs.KzgVerifyBlobKzgProofBatchEqual
import Reference.KzgVerifyBlobKzgProofBatch

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 6500000
open Crypto.Baseline Crypto.Kzg.BatchResult Crypto.BlsMillerLoop
namespace Crypto.Kzg.VerifyBlobKzgProofBatch

example (v : Input) : reference v = run v.capacity (required v.blobs.size) (fun _ =>
    EthLib.Cryptography.Kzg.verifyBlobKzgProofBatch v.setup v.blobs v.commitments v.proofs) := rfl

example (v : Input) (h : v.capacity < required v.blobs.size) :
    reference v = (1,none) := short _ h

example (v : Input) (h : required v.blobs.size ≤ v.capacity) :
    (reference v).1 ≠ 1 := sufficient _ h

example (v : Input) (b : Bool) : reference v = (0,some b) ↔
    required v.blobs.size ≤ v.capacity ∧
      EthLib.Cryptography.Kzg.verifyBlobKzgProofBatch v.setup v.blobs v.commitments v.proofs = .ok b :=
  success _ _

namespace ARM64
open Native

example : Stateless.Equal specification.requirements := kzg_verify_blob_kzg_proof_batch.equal

variable {base : Address} (c d : Call base) (out : Crypto.ARM64.CallFrame.State)

example : c.cpu.pc = base ∧
    (Calls.program (Binding.placement c.info.context.image) base).CodeLoaded c.cpu.mem := c.code

example : c.info.context.profile = Binding.placement c.info.context.image := c.entry.profile

example : (Initialize.frame c.cpu).size = 4032 := Initialize.documented c.cpu

example : specification.stepBound c =
    Journey.limit c.info.scope c.info.context (c.info.layout.buffers c.info.arg) c.info.arg.blobs.size := rfl

example : Caller.Contents c.info.layout c.info.arg c.cpu.mem :=
  c.entry.plan.stages.challenge.validation.setup.inputs

example (q : Address) : c.info.scope.exclusive q ↔
    (c.info.layout.scratch c.info.arg).Contains q ∨ c.info.layout.out.Contains q ∨
    (Initialize.frame c.cpu).full.Contains q := c.entry.exclusive q

example : specification.samePublic c d ↔
    c.info = d.info ∧ c.cpu.sp = d.cpu.sp ∧ c.cpu.readReg64 .lr = d.cpu.readReg64 .lr := Iff.rfl

example (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation)
    (h : specification.scheduled c env log out) :
  Scheduled c.info.program (Callee c.info.program) env 0 ⟨c.cpu,c.fpcr⟩ log out := h

example (h : specification.result c out) : out.cpu.readReg64 .x0 = (reference c.info.arg).1 ∧
    (∀ b, (reference c.info.arg).2 = some b →
      out.cpu.mem.read64 c.info.layout.valid = if b then 1 else 0) := h.post.answer

example (h : specification.result c out) (bad : out.cpu.readReg64 .x0 ≠ 0) :
    Unchanged c.cpu.mem out.cpu.mem c.info.layout.out :=
  h.post.rollback (no_output_on_error _ (h.post.answer.1 ▸ bad))

example (h : specification.result c out) :
    Caller.Contents c.info.layout c.info.arg out.cpu.mem ∧
    Unchanged c.cpu.mem out.cpu.mem c.info.layout.header ∧
    (c.info.arg.capacity < required c.info.arg.blobs.size →
      Unchanged c.cpu.mem out.cpu.mem (c.info.layout.scratch c.info.arg)) :=
  ⟨h.post.inputs,h.post.boundary.header,h.post.boundary.short⟩

example (h : specification.result c out) (q : Address) (guard : c.info.scope.protected q)
    (away : ¬c.info.scope.exclusive q) : out.cpu.mem.cells q = c.cpu.mem.cells q := by
  have free := mt (c.entry.exclusive q).mpr away
  exact h.post.boundary.frame q guard (fun hit => free (.inl hit))
    (fun hit => free (.inr (.inr hit))) (fun hit => free (.inr (.inl hit)))

example (h : specification.result c out) : Epilogue.Restores c.cpu out.cpu := h.post.restore

example (h : specification.result c out) :
    out.cpu.status = .Running ∧ out.fpcr = c.fpcr ∧ out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18 ∧
    Crypto.ARM64.SHA.PreservedVectors c.cpu out.cpu ∧ out.cpu.fpsr = c.cpu.fpsr ∧
    out.cpu.tpidrEl0 = c.cpu.tpidrEl0 :=
  ⟨h.live,h.fpcr,h.x18,h.vectors,h.fpsr,h.threadPointer⟩

end ARM64

namespace RISCV64
open Native
open Crypto.RISCV64.SailPort

example : Stateless.Equal specification.requirements := kzg_verify_blob_kzg_proof_batch.equal

variable {base : Address} (c d : Call base) (out : Crypto.RISCV64.CPU)

example : c.cpu.pc = base ∧
    Placed.Installed (Binding.placement c.info.context.image) base c.cpu := c.code

example : c.info.context.profile = Binding.placement c.info.context.image := c.entry.profile

example : (Initialize.frame c.cpu).size = 4064 := Initialize.documented c.cpu

example : specification.stepBound c =
    Journey.limit c.info.scope c.info.context (c.info.layout.buffers c.info.arg) c.info.arg.blobs.size := rfl

example : Caller.Contents c.info.layout c.info.arg c.cpu.mem :=
  c.entry.plan.stages.challenge.validation.setup.inputs

example (q : Address) : c.info.scope.exclusive q ↔
    (c.info.layout.scratch c.info.arg).Contains q ∨ c.info.layout.out.Contains q ∨
    (Initialize.frame c.cpu).full.Contains q := c.entry.exclusive q

example : specification.samePublic c d ↔
    c.info = d.info ∧ c.cpu.reg 2 = d.cpu.reg 2 ∧ c.cpu.reg 1 = d.cpu.reg 1 := Iff.rfl

example (env : c.Environment) (log : List (List Crypto.BlsFp12Frobenius.RISCV64.Observation))
    (h : specification.scheduled c env log out) :
  ∃ last, Scheduled c.info.program (Callee c.info.program) env.toAmbient 0 env.machine c.cpu log last out ∧
    StateAgrees last out ∧ SystemRegistersAgree env.machine last := h

example (h : specification.result c out) : out.reg 10 = (reference c.info.arg).1 ∧
    (∀ b, (reference c.info.arg).2 = some b →
      out.mem.read64 c.info.layout.valid = if b then 1 else 0) := h.post.answer

example (h : specification.result c out) (bad : out.reg 10 ≠ 0) :
    Unchanged c.cpu.mem out.mem c.info.layout.out :=
  h.post.rollback (no_output_on_error _ (h.post.answer.1 ▸ bad))

example (h : specification.result c out) :
    Caller.Contents c.info.layout c.info.arg out.mem ∧
    Unchanged c.cpu.mem out.mem c.info.layout.header ∧
    (c.info.arg.capacity < required c.info.arg.blobs.size →
      Unchanged c.cpu.mem out.mem (c.info.layout.scratch c.info.arg)) :=
  ⟨h.post.inputs,h.post.boundary.header,h.post.boundary.short⟩

example (h : specification.result c out) (q : Address) (guard : c.info.scope.protected q)
    (away : ¬c.info.scope.exclusive q) : out.mem.cells q = c.cpu.mem.cells q := by
  have free := mt (c.entry.exclusive q).mpr away
  exact h.post.boundary.frame q guard (fun hit => free (.inl hit))
    (fun hit => free (.inr (.inr hit))) (fun hit => free (.inr (.inl hit)))

example (h : specification.result c out) : Epilogue.Restores c.cpu out := h.post.restore

example (h : specification.result c out) :
    out.pc = c.cpu.reg 1 ∧ out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4 :=
  ⟨h.returned,h.gp,h.tp⟩

end RISCV64

namespace X86_64
open Native

example : Stateless.Equal (@specification ⟨false⟩).requirements := kzg_verify_blob_kzg_proof_batch.equal
example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.kzg_verify_blob_kzg_proof_batch.equal

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

variable {base : Address} (c d : Call base) (out : X86.Cpu)

example : c.cpu.rip = base ∧
    Crypto.X86_64.FieldReplay.loaded (Calls.bytes Crypto.BlsG2Double.X86_64.hasADX (Binding.placement c.info.context.image)) base c.cpu := c.code

example : c.info.context.profile = Binding.placement c.info.context.image := c.entry.profile

example : (Initialize.frame c.cpu).size + 8 = 3856 := Initialize.documented c.cpu

example : specification.stepBound c =
    Journey.limit c.info.scope c.info.context (c.info.layout.buffers c.info.arg) c.info.arg.blobs.size := rfl

example : Caller.Contents c.info.layout c.info.arg (Crypto.X86_64.byteView c.cpu.mem) :=
  c.entry.plan.stages.challenge.validation.setup.inputs

example (q : Address) : c.info.scope.exclusive q ↔
    (c.info.layout.scratch c.info.arg).Contains q ∨ c.info.layout.out.Contains q ∨
    (Initialize.frame c.cpu).full.Contains q := c.entry.exclusive q

example : specification.samePublic c d ↔
    c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp ∧
    c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp) := Iff.rfl

example (env : c.Environment) (log : List Crypto.X86_64.Event)
    (h : specification.scheduled c env log out) :
  Scheduled c.info.program (Callee c.info.program) env 0 c.cpu log out := h

example (h : specification.result c out) : out.regs.get .rax = (reference c.info.arg).1 ∧
    (∀ b, (reference c.info.arg).2 = some b →
      (Crypto.X86_64.byteView out.mem).read64 c.info.layout.valid = if b then 1 else 0) := h.post.answer

example (h : specification.result c out) (bad : out.regs.get .rax ≠ 0) :
    Unchanged (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView out.mem) c.info.layout.out :=
  h.post.rollback (no_output_on_error _ (h.post.answer.1 ▸ bad))

example (h : specification.result c out) :
    Caller.Contents c.info.layout c.info.arg (Crypto.X86_64.byteView out.mem) ∧
    Unchanged (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView out.mem) c.info.layout.header ∧
    (c.info.arg.capacity < required c.info.arg.blobs.size →
      Unchanged (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView out.mem) (c.info.layout.scratch c.info.arg)) :=
  ⟨h.post.inputs,h.post.boundary.header,h.post.boundary.short⟩

example (h : specification.result c out) (q : Address) (guard : c.info.scope.protected q)
    (away : ¬c.info.scope.exclusive q) : (Crypto.X86_64.byteView out.mem).cells q = (Crypto.X86_64.byteView c.cpu.mem).cells q := by
  have free := mt (c.entry.exclusive q).mpr away
  exact h.post.boundary.frame q guard (fun hit => free (.inl hit))
    (fun hit => free (.inr (.inr hit))) (fun hit => free (.inr (.inl hit)))

example (h : specification.result c out) : Epilogue.Restores c.cpu out := h.post.restore

example (h : specification.result c out) :
    out.ms = none ∧
    Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu :=
  ⟨h.live,h.platform⟩

end X86_64

end Crypto.Kzg.VerifyBlobKzgProofBatch
