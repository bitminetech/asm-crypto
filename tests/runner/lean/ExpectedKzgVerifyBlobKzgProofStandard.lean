import Proofs.KzgVerifyBlobKzgProofEqual
import Reference.KzgVerifyBlobKzgProof

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency true

open Crypto.Baseline

namespace Crypto.Kzg.VerifyBlobKzgProof

example (v : Input) : reference v =
    EthLib.Cryptography.Kzg.verifyBlobKzgProof v.setup v.blob v.commitment v.proof := rfl

namespace ARM64
open Stages

example : Stateless.Equal specification.requirements := kzg_verify_blob_kzg_proof.equal

example {base} (c : Call base) :
    specification.stepBound c = 114164074 +
      (let addr := base + BitVec.ofInt 64 (Wrapper.Follow.delta .challenge)
       Crypto.Kzg.Challenge.ARM64.Accelerated.budget
         (Crypto.Kzg.Challenge.ARM64.address c.info.variant addr .hash) ((stack c.cpu).child - 96#64)
         (c.info.layout.temp.base + 8#64) (addr + 180#64)) := by
  have fixed : 14 + (5 + (9 + more (6 + (parseLimit + (2 + (9 +
      (10 + (Crypto.Kzg.Challenge.ARM64.stepBound + evaluationBound)))))))) = 114164074 := by decide +kernel
  have add (a b d e : Nat) :
      14 + (5 + (9 + (6 + a + (2 + (9 + (6 + (b + (2 + (9 + (10 + ((d + e) + evaluationBound))))))))))) =
      14 + (5 + (9 + (6 + a + (2 + (9 + (6 + (b + (2 + (9 + (10 + (d + evaluationBound))))))))))) + e := by omega
  rw [← fixed]
  exact add decodeBound parseLimit Crypto.Kzg.Challenge.ARM64.stepBound _

example {base} (c : Call base) :
    c.cpu.readReg64 .x0 = c.info.layout.settings ∧
    c.cpu.readReg64 .x1 = c.info.layout.blob ∧
    c.cpu.readReg64 .x2 = c.info.layout.commitment ∧
    c.cpu.readReg64 .x3 = c.info.layout.proof ∧
    c.cpu.readReg64 .x4 = c.info.layout.work ∧
    c.cpu.readReg64 .x5 = c.info.layout.valid ∧
    (stack c.cpu).full.bytes = 4048 ∧ c.info.layout.setup.bytes = 1198368 ∧
    c.info.layout.out.bytes = 8 ∧ required = 2097152 ∧
    Contents c.info.layout c.info.arg (memory c.cpu) := by
  have h := c.initial.decoder.rights.entry
  exact ⟨h.regs.settings,h.regs.blob,h.regs.commitment,h.regs.proof,h.regs.scratch,
    h.regs.valid,rfl,rfl,rfl,rfl,h.data⟩

example {base} (c d : Call base) (h : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.sp = d.cpu.sp :=
  ⟨h.1,h.2.sp⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (h : specification.scheduled c env log out) :
    Stages.Scheduled base env Crypto.Kzg.FrPow.ARM64.modelStep
      (Crypto.Kzg.FrPow.ARM64.modelEnvironment env) 0 ⟨c.cpu,c.fpcr⟩ log out := h

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
    BlsXmd.ARM64.ProfileABI c.info.variant.fast c.cpu out.cpu ∧ out.fpcr = c.fpcr :=
  ⟨h.returned,h.live,h.abi,h.fpcr⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.readReg64 .x0 = status c.info.arg ∧
    (out.cpu.readReg64 .x0 = 0 → ∃ b, EthLib.Cryptography.Kzg.verifyBlobKzgProof c.info.arg.setup c.info.arg.blob
      c.info.arg.commitment c.info.arg.proof = .ok b ∧
      out.cpu.mem.read64 c.info.layout.valid = if b then 1 else 0) ∧
    (out.cpu.readReg64 .x0 ≠ 0 → BlsMillerLoop.Unchanged (memory c.cpu) out.cpu.mem c.info.layout.out) ∧
    BlsMillerLoop.Unchanged (memory c.cpu) out.cpu.mem c.info.layout.header ∧
    (c.info.arg.capacity < 2097152 →
      BlsMillerLoop.Unchanged (memory c.cpu) out.cpu.mem (c.info.layout.scratch c.info.arg)) ∧
    (∀ p, c.info.sc.protected p → ¬owned c.info.layout c.info.arg (stack c.cpu) p →
      out.cpu.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.returned,h.published.value,h.published.rollback,h.published.header,
    h.published.small,h.published.frame⟩

end ARM64

namespace RISCV64
open Stages

example : Stateless.Equal specification.requirements := kzg_verify_blob_kzg_proof.equal

example {base} (c : Call base) :
    specification.stepBound c = 263188181 := by
  change Stages.instructionBound = _
  decide +kernel

example {base} (c : Call base) :
    c.cpu.reg 10#5 = c.info.layout.settings ∧
    c.cpu.reg 11#5 = c.info.layout.blob ∧
    c.cpu.reg 12#5 = c.info.layout.commitment ∧
    c.cpu.reg 13#5 = c.info.layout.proof ∧
    c.cpu.reg 14#5 = c.info.layout.work ∧
    c.cpu.reg 15#5 = c.info.layout.valid ∧
    (stack c.cpu).full.bytes = 4176 ∧ c.info.layout.setup.bytes = 1198368 ∧
    c.info.layout.out.bytes = 8 ∧ required = 2097152 ∧
    Contents c.info.layout c.info.arg (memory c.cpu) := by
  have h := c.initial.setup.decoder.rights.entry
  exact ⟨h.regs.settings,h.regs.blob,h.regs.commitment,h.regs.proof,h.regs.scratch,
    h.regs.valid,rfl,rfl,rfl,rfl,h.data⟩

example {base} (c d : Call base) (h : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.reg 2#5 = d.cpu.reg 2#5 :=
  ⟨h.1,h.2.2.sp⟩

example {base} (c : Call base) (env : c.Environment) (log : List (List Crypto.BlsFp12Frobenius.RISCV64.Observation)) (out : Crypto.RISCV64.CPU)
    (h : specification.scheduled c env log out) :
    ∃ final serial, Journey base env.toAmbient 0 env.machine c.cpu c.cpu log final serial out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧
      Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := h

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.pc = c.cpu.reg 1 ∧ BlsXmd.RISCV64.ABI c.cpu out := ⟨h.returned,h.abi⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10#5 = status c.info.arg ∧
    (out.reg 10#5 = 0 → ∃ b, EthLib.Cryptography.Kzg.verifyBlobKzgProof c.info.arg.setup c.info.arg.blob
      c.info.arg.commitment c.info.arg.proof = .ok b ∧
      out.mem.read64 c.info.layout.valid = if b then 1 else 0) ∧
    (out.reg 10#5 ≠ 0 → BlsMillerLoop.Unchanged (memory c.cpu) out.mem c.info.layout.out) ∧
    BlsMillerLoop.Unchanged (memory c.cpu) out.mem c.info.layout.header ∧
    (c.info.arg.capacity < 2097152 →
      BlsMillerLoop.Unchanged (memory c.cpu) out.mem (c.info.layout.scratch c.info.arg)) ∧
    (∀ p, c.info.sc.protected p → ¬owned c.info.layout c.info.arg (stack c.cpu) p →
      out.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.returned,h.published.value,h.published.rollback,h.published.header,
    h.published.small,h.published.frame⟩

end RISCV64

namespace X86_64
open Stages

example : Stateless.Equal (@specification ⟨false⟩).requirements := kzg_verify_blob_kzg_proof.equal

example {base} (c : @Call ⟨false⟩ base) :
    (@specification ⟨false⟩).stepBound c = 175576112 := by
  change @Stages.instructionBound ⟨false⟩ = _
  have bytes : (ByteArray.mk (Array.replicate 131152 0)).size = 131152 := Array.size_replicate
  simp only [instructionBound,bodyBound,more,parseBound,challengeBound,
    Crypto.Kzg.Challenge.X86_64.stepBound,Crypto.Kzg.Challenge.X86_64.hardwareSteps,
    Crypto.X86_64.SHA.paddingCode,bytes]
  decide +kernel

example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.kzg_verify_blob_kzg_proof.equal

example {base} (c : @Call ⟨true⟩ base) :
    (@specification ⟨true⟩).stepBound c = 133041134 := by
  change @Stages.instructionBound ⟨true⟩ = _
  have bytes : (ByteArray.mk (Array.replicate 131152 0)).size = 131152 := Array.size_replicate
  simp only [instructionBound,bodyBound,more,parseBound,challengeBound,
    Crypto.Kzg.Challenge.X86_64.stepBound,Crypto.Kzg.Challenge.X86_64.hardwareSteps,
    Crypto.X86_64.SHA.paddingCode,bytes]
  decide +kernel

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

example {base} (c : Call base) :
    c.cpu.regs.get .rdi = c.info.layout.settings ∧
    c.cpu.regs.get .rsi = c.info.layout.blob ∧
    c.cpu.regs.get .rdx = c.info.layout.commitment ∧
    c.cpu.regs.get .rcx = c.info.layout.proof ∧
    c.cpu.regs.get .r8 = c.info.layout.work ∧
    c.cpu.regs.get .r9 = c.info.layout.valid ∧
    (stack c.cpu).full.bytes = 3816 ∧ c.info.layout.setup.bytes = 1198368 ∧
    c.info.layout.out.bytes = 8 ∧ required = 2097152 ∧
    Contents c.info.layout c.info.arg (memory c.cpu) := by
  have h := c.initial.decoder.rights.entry
  exact ⟨h.regs.settings,h.regs.blob,h.regs.commitment,h.regs.proof,h.regs.scratch,
    h.regs.valid,rfl,rfl,rfl,rfl,h.data⟩

example {base} (c d : Call base) (h : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp :=
  ⟨h.1,h.2.2.sp⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (h : specification.scheduled c env log out) :
    Scheduled base c.info.auth env 0 c.cpu log out := h

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    BlsXmd.X86_64.Returned c.cpu out ∧
    Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu := ⟨h.abi,h.platform⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = status c.info.arg ∧
    (out.regs.get .rax = 0 → ∃ b, EthLib.Cryptography.Kzg.verifyBlobKzgProof c.info.arg.setup c.info.arg.blob
      c.info.arg.commitment c.info.arg.proof = .ok b ∧
      (memory out).read64 c.info.layout.valid = if b then 1 else 0) ∧
    (out.regs.get .rax ≠ 0 → BlsMillerLoop.Unchanged (memory c.cpu) (memory out) c.info.layout.out) ∧
    BlsMillerLoop.Unchanged (memory c.cpu) (memory out) c.info.layout.header ∧
    (c.info.arg.capacity < 2097152 →
      BlsMillerLoop.Unchanged (memory c.cpu) (memory out) (c.info.layout.scratch c.info.arg)) ∧
    (∀ p, c.info.sc.protected p → ¬owned c.info.layout c.info.arg (stack c.cpu) p →
      (memory out).cells p = (memory c.cpu).cells p) :=
  ⟨h.published.returned,h.published.value,h.published.rollback,h.published.header,
    h.published.small,h.published.frame⟩

end X86_64

end Crypto.Kzg.VerifyBlobKzgProof
