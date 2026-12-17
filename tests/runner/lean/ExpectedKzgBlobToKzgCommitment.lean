import Proofs.KzgBlobToKzgCommitmentEqual
import Proofs.KzgBlobToKzgCommitment.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 500000

open Crypto.Kzg.BlobToKzgCommitment
open EthLib.Cryptography.Kzg (Blob TrustedSetup blobToKzgCommitment)

example (size : Nat) (st : TrustedSetup) (blob : Blob) :
    reference size st blob = if size < 2097152 then ((1 : BitVec 64), none)
      else match blobToKzgCommitment st blob with
           | .error _ => ((10 : BitVec 64), none)
           | .ok commitment => ((0 : BitVec 64), some commitment) := by
  unfold reference required
  split
  · rfl
  · cases blobToKzgCommitment st blob <;> rfl

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

example : Crypto.Baseline.Stateless.Equal (kzg_blob_to_kzg_commitment.requirements) := kzg_blob_to_kzg_commitment.equal
example : stepBound = 3705849710 := by decide +kernel

example (s : Arm64.State) : (frame s).bytes = 1616 := rfl

example {base size rom} (st : TrustedSetup) (s out : Arm64.State) (c : Invocation rom base s size) (r : Result c st out) :
    reference size st (source s) = (out.readReg64 .x0, if out.readReg64 .x0 = 0 then
      some (commitment s out size) else none) ∧
    (2097152 ≤ size → out.readReg64 .x0 ≠ 1) ∧
    (out.readReg64 .x0 ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.readReg64 .lr :=
  ⟨r.exactResult, r.sufficient, r.failure, r.returns⟩

end Crypto.Kzg.BlobToKzgCommitment.ARM64

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

example : Crypto.Baseline.Stateless.Equal (kzg_blob_to_kzg_commitment.requirements .baseline) := kzg_blob_to_kzg_commitment.equal .baseline
example : stepBound = 8164870295 := by decide +kernel
example : Crypto.Baseline.Stateless.Equal (kzg_blob_to_kzg_commitment.requirements .sha) := kzg_blob_to_kzg_commitment.equal .sha

example (s : X86.Cpu) : (frame s).bytes + 8 = 1560 := rfl

example {profile base size rom} (st : TrustedSetup) (s out : X86.Cpu) (c : Invocation rom profile base s size) (r : Result c st out) :
    reference size st (source s) = (out.regs.get .rax, if out.regs.get .rax = 0 then
      some (commitment s out size) else none) ∧
    (2097152 ≤ size → out.regs.get .rax ≠ 1) ∧
    (out.regs.get .rax ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.read p = s.mem.read p) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

end Crypto.Kzg.BlobToKzgCommitment.X86_64

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

example : Crypto.Baseline.Stateless.Equal (kzg_blob_to_kzg_commitment.requirements) := kzg_blob_to_kzg_commitment.equal
example : stepBound = 7011819500 := by decide +kernel

example (s : Crypto.RISCV64.CPU) : (frame s).bytes = 1728 := rfl

example {base size rom} (st : TrustedSetup) (s out : Crypto.RISCV64.CPU) (c : Invocation rom base s size) (r : Result c st out) :
    reference size st (source s) = (out.reg 10#5, if out.reg 10#5 = 0 then
      some (commitment s out size) else none) ∧
    (2097152 ≤ size → out.reg 10#5 ≠ 1) ∧
    (out.reg 10#5 ≠ 0 → ∀ p, (buffers s size).output.Contains p → out.mem.cells p = s.mem.cells p) ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.exactResult, r.sufficient, r.failure, r.link, r.stack⟩

open Crypto.RISCV64.SailPort
example {base} (c : Call base) (env : Environment c.rom base c.cpu c.size) (events : Trace)
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c env events out) :
    ∃ es f m n u, events = es ++ f ∧ History c.ready env es m u ∧
      SailWrapper env.schedule es.length m u f n out ∧ StateAgrees n out ∧
      SystemRegistersAgree env.machine n := h

end Crypto.Kzg.BlobToKzgCommitment.RISCV64
