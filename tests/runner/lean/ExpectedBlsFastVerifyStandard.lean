import Proofs.BlsFastVerifyEqual
import Reference.BlsFastVerify

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

open Crypto.Baseline
open Crypto.X86_64.SHA (stablePlatform)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsCoreVerify (publicKey wire)

namespace Crypto.BlsFastVerify

namespace ARM64
open Stages

example : Stateless.Equal specification.requirements := bls_fast_verify.equal

example {base} (c : Call base) :
    specification.stepBound c =
      c.info.layout.keys.count * 8569071 + 64 + 232969 + (704636 + (10379054 + (8559325 + (86 + (6 + (23 + c.info.hash.plan.workerCost + 227377351 + 7) + 2 + 66509387)))) + 8) + 42 := by
  have core : BlsCoreVerify.ARM64.Stages.instructionBound
      (l := c.info.layout.core (stack c.cpu)) c.info.hash = 704636 + (10379054 + (8559325 + (86 + (6 + (23 + c.info.hash.plan.workerCost + 227377351 + 7) + 2 + 66509387)))) + 8 := by
    have parse : BlsCoreVerify.ARM64.Stages.parseLimit = 704636 := by decide +kernel
    have group : BlsCoreVerify.ARM64.Stages.groupLimit = 10379054 := by decide +kernel
    have check : BlsCoreVerify.ARM64.Stages.validationLimit = 8559325 := by decide +kernel
    have neg : BlsCoreVerify.ARM64.Stages.negateLimit = 86 := by decide +kernel
    have suffix : BlsHashToG2Point.ARM64.Stages.suffixBound = 227377351 := by decide +kernel
    have pair : BlsCoreVerify.ARM64.Stages.pairLimit = 66509387 := by decide +kernel
    rw [← parse, ← group, ← check, ← neg, ← suffix, ← pair]
    rfl
  have rounds : BlsAggregateKeys.ARM64.roundBound = 8569071 := by decide +kernel
  have encoded : Stages.encodeLimit = 232969 := by decide +kernel
  have entry := c.initial.entry.first
  have keys : BlsAggregateKeys.ARM64.list (launch c.cpu) =
      c.info.layout.keys.keys (memory (launch c.cpu)) :=
    (entry.landed.sum_entry (entry.data c.initial.entry)).keys
  change Stages.instructionBound c.info.hash c.cpu = _
  rw [Stages.instructionBound,BlsAggregateKeys.ARM64.instructionBound]
  rw [← rounds,← encoded,← core,← BlsAggregateKeys.Header.count_eq c.info.layout.keys (memory (launch c.cpu)),← keys]

example {base} (c : Call base) :
    c.cpu.readReg64 .x0 = c.info.layout.keys.base ∧
    c.cpu.readReg64 .x1 = c.info.msg.region.base ∧
    c.cpu.readReg64 .x2 = c.info.layout.signature ∧
    c.cpu.readReg64 .x3 = c.info.layout.work.base ∧
    c.cpu.readReg64 .x4 = c.info.layout.valid ∧
    8184 + c.info.layout.msg.size ≤ c.info.layout.work.bytes ∧
    BlsAggregateKeys.Header.read (memory c.cpu) c.info.layout.keys.base = c.info.layout.keys ∧
    (stack c.cpu).size = 4256 ∧ 4256 ≤ c.cpu.sp.toNat := by
  have r := c.initial.entry.regs
  have room := c.initial.entry.inputs
  exact ⟨r.key,r.message,r.signature,r.work,r.output,room.valid.capacity,c.initial.entry.data.header,rfl,room.room⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (run : specification.scheduled c env log out) :
    Crypto.BlsXmd.ARM64.Schedule (Stages.image base c.info.context) env c.info.context.image.fast
      c.info.context.sha Crypto.Kzg.FrPow.ARM64.modelStep (Crypto.Kzg.FrPow.ARM64.modelEnvironment env)
      0 ⟨c.cpu,c.fpcr⟩ log out := run

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.sp = d.cpu.sp ∧
    c.cpu.readReg64 .lr = d.cpu.readReg64 .lr ∧
    c.info.layout.keys.keys (memory c.cpu) = c.info.layout.keys.keys (memory d.cpu) ∧
    wire (c.info.layout.core (stack c.cpu)) (memory c.cpu) = wire (c.info.layout.core (stack d.cpu)) (memory d.cpu) := by
  have pub := same.2
  exact ⟨same.1,pub.sp,pub.link,pub.keys,pub.sig⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
    Crypto.BlsXmd.ARM64.ProfileABI c.info.context.image.fast c.cpu out.cpu ∧ out.fpcr = c.fpcr :=
  ⟨h.returned,h.live,h.abi,h.fpcr⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.mem.read64 c.info.layout.valid =
      (if EthLib.Cryptography.Bls.Signatures.fastAggregateVerify
        (c.info.layout.keys.keys (memory c.cpu)).toArray c.info.layout.msg
        (wire (c.info.layout.core (stack c.cpu)) (memory c.cpu)) then 1 else 0) ∧
    (∀ p, c.info.sc.protected p → ¬c.info.layout.work.Contains p → ¬c.info.layout.out.Contains p →
      ¬(stack c.cpu).full.Contains p → out.cpu.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.ethlib,fun p hit w o k => h.published.frame p hit
    (fun h => h.elim w (fun v => v.elim o k))⟩

end ARM64

namespace RISCV64
open Stages

example : Stateless.Equal specification.requirements := bls_fast_verify.equal

example {base} (c : Call base) :
    specification.stepBound c =
      c.info.layout.keys.count * 16664737 + 255 + ((3224960 + (23863011 + (16645592 + (247 + (7 + (31 + c.info.hash.plan.workerCost + 521987561 + 15) + 2 + 164432722)))) + 15) + 505396 + 16) + 42 := by
  have core : BlsCoreVerify.RISCV64.Stages.instructionBound
      (l := c.info.layout.core (stack c.cpu)) c.info.hash = 3224960 + (23863011 + (16645592 + (247 + (7 + (31 + c.info.hash.plan.workerCost + 521987561 + 15) + 2 + 164432722)))) + 15 := by
    have parse : BlsCoreVerify.RISCV64.Stages.parseLimit = 3224960 := by decide +kernel
    have group : BlsCoreVerify.RISCV64.Stages.groupLimit = 23863011 := by decide +kernel
    have check : 7 + BlsKeyValidatePoint.RISCV64.instructionBound + 2 = 16645592 := by decide +kernel
    have neg : BlsCoreVerify.RISCV64.Stages.negateLimit = 247 := by decide +kernel
    have suffix : BlsHashToG2Point.RISCV64.Stages.suffixBound = 521987561 := by decide +kernel
    have pair : BlsCoreVerify.RISCV64.Stages.pairLimit = 164432722 := by decide +kernel
    change BlsCoreVerify.RISCV64.Stages.beforeLimit + BlsCoreVerify.RISCV64.Stages.middleLimit (l := c.info.layout.core (stack c.cpu)) c.info.hash + 15 = _
    rw [← parse, ← group, ← neg, ← suffix, ← pair, ← check]
    have combine (a b k t : Nat) :
        (a + (b + 7)) + (k + (2 + t)) + 15 = a + (b + (7 + k + 2 + t)) + 15 := by
      simp only [Nat.add_assoc]
    exact combine BlsCoreVerify.RISCV64.Stages.parseLimit BlsCoreVerify.RISCV64.Stages.groupLimit BlsKeyValidatePoint.RISCV64.instructionBound
      (BlsCoreVerify.RISCV64.Stages.successLimit (l := c.info.layout.core (stack c.cpu)) c.info.hash)
  have rounds : BlsAggregateKeys.RISCV64.roundBound = 16664737 := by decide +kernel
  have encoded : BlsG1Compress.RISCV64.instructionBound = 505396 := by decide +kernel
  have entry := c.initial.entry.first
  have keys : BlsAggregateKeys.RISCV64.list (launch base c.cpu) =
      c.info.layout.keys.keys (memory (launch base c.cpu)) :=
    (entry.landed.sum_entry (entry.data c.initial.entry)).keys
  change Stages.instructionBound (base := base) c.info.hash c.cpu = _
  rw [Stages.instructionBound,Stages.resumeLimit,BlsAggregateKeys.RISCV64.instructionBound]
  rw [← rounds,← encoded,← core,← BlsAggregateKeys.Header.count_eq c.info.layout.keys (memory (launch base c.cpu)),← keys]

example {base} (c : Call base) :
    c.cpu.reg 10 = c.info.layout.keys.base ∧
    c.cpu.reg 11 = c.info.msg.region.base ∧
    c.cpu.reg 12 = c.info.layout.signature ∧
    c.cpu.reg 13 = c.info.layout.work.base ∧
    c.cpu.reg 14 = c.info.layout.valid ∧
    8184 + c.info.layout.msg.size ≤ c.info.layout.work.bytes ∧
    BlsAggregateKeys.Header.read (memory c.cpu) c.info.layout.keys.base = c.info.layout.keys ∧
    (stack c.cpu).size = 4384 ∧ 4384 ≤ (c.cpu.reg 2).toNat := by
  have r := c.initial.entry.regs
  have room := c.initial.entry.inputs
  exact ⟨r.key,r.message,r.signature,r.work,r.output,room.valid.capacity,c.initial.entry.data.header,rfl,room.room⟩

example {base} (c : Call base) (env : c.Environment) (log : BlsCoreVerify.RISCV64.Stages.Log) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env log out) :
    ∃ final,
      BlsCoreVerify.RISCV64.Stages.Scheduled env.toAmbient 0 env.machine c.cpu log final out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧ Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := run

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ (c.cpu.reg 2) = (d.cpu.reg 2) ∧
    c.cpu.reg 1 = d.cpu.reg 1 ∧
    c.info.layout.keys.keys (memory c.cpu) = c.info.layout.keys.keys (memory d.cpu) ∧
    wire (c.info.layout.core (stack c.cpu)) (memory c.cpu) = wire (c.info.layout.core (stack d.cpu)) (memory d.cpu) := by
  have pub := same.2.2
  exact ⟨same.1,pub.sp,same.2.1,pub.keys,pub.sig⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.pc = c.cpu.reg 1 ∧ Crypto.BlsXmd.RISCV64.ABI c.cpu out :=
  ⟨h.returned,h.abi⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.mem.read64 c.info.layout.valid =
      (if EthLib.Cryptography.Bls.Signatures.fastAggregateVerify
        (c.info.layout.keys.keys (memory c.cpu)).toArray c.info.layout.msg
        (wire (c.info.layout.core (stack c.cpu)) (memory c.cpu)) then 1 else 0) ∧
    (∀ p, c.info.sc.protected p → ¬c.info.layout.work.Contains p → ¬c.info.layout.out.Contains p →
      ¬(stack c.cpu).full.Contains p → out.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.ethlib,fun p hit w o k => h.published.frame p hit
    (fun h => h.elim w (fun v => v.elim o k))⟩

end RISCV64

namespace X86_64
open Stages

example : Stateless.Equal (@specification ⟨false⟩).requirements := bls_fast_verify.equal
example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.bls_fast_verify.equal

section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨false⟩

example {base} (c : Call base) :
    specification.stepBound c =
      c.info.layout.keys.count * 11704766 + 139 + 503902 + (1595626 + (15888943 + (11691574 + (206 + (6 + (21 + c.info.hash.plan.workerCost + 360595591 + 8) + 2 + 108803932)))) + 8) + 42 := by
  have core : BlsCoreVerify.X86_64.Stages.instructionBound
      (l := c.info.layout.core (stack c.cpu)) c.info.hash = 1595626 + (15888943 + (11691574 + (206 + (6 + (21 + c.info.hash.plan.workerCost + 360595591 + 8) + 2 + 108803932)))) + 8 := by
    have parse : BlsCoreVerify.X86_64.Stages.parseLimit false = 1595626 := by decide +kernel
    have group : BlsCoreVerify.X86_64.Stages.groupLimit false = 15888943 := by decide +kernel
    have check : BlsCoreVerify.X86_64.Stages.validationLimit false = 11691574 := by decide +kernel
    have neg : BlsCoreVerify.X86_64.Stages.negateLimit = 206 := by decide +kernel
    have suffix : BlsHashToG2Point.X86_64.Stages.suffixBound = 360595591 := by decide +kernel
    have pair : BlsCoreVerify.X86_64.Stages.pairLimit = 108803932 := by decide +kernel
    rw [← parse, ← group, ← check, ← neg, ← suffix, ← pair]
    rfl
  have rounds : BlsAggregateKeys.X86_64.roundBound false = 11704766 := by decide +kernel
  have encoded : Stages.encodeLimit false = 503902 := by decide +kernel
  have entry := c.initial.entry.first
  have keys : BlsAggregateKeys.X86_64.list (launch false c.cpu) =
      c.info.layout.keys.keys (memory (launch false c.cpu)) :=
    (entry.landed.sum_entry (entry.data c.initial.entry)).keys
  change Stages.instructionBound c.info.hash c.cpu = _
  rw [Stages.instructionBound,BlsAggregateKeys.X86_64.instructionBound]
  rw [← rounds,← encoded,← core,← BlsAggregateKeys.Header.count_eq c.info.layout.keys (memory (launch false c.cpu)),← keys]
  rfl

end

section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨true⟩

example {base} (c : Call base) :
    specification.stepBound c =
      c.info.layout.keys.count * 8278640 + 139 + 502570 + (1594072 + (11595685 + (8269444 + (206 + (6 + (21 + c.info.hash.plan.workerCost + 274208731 + 8) + 2 + 79116982)))) + 8) + 42 := by
  have core : BlsCoreVerify.X86_64.Stages.instructionBound
      (l := c.info.layout.core (stack c.cpu)) c.info.hash = 1594072 + (11595685 + (8269444 + (206 + (6 + (21 + c.info.hash.plan.workerCost + 274208731 + 8) + 2 + 79116982)))) + 8 := by
    have parse : BlsCoreVerify.X86_64.Stages.parseLimit true = 1594072 := by decide +kernel
    have group : BlsCoreVerify.X86_64.Stages.groupLimit true = 11595685 := by decide +kernel
    have check : BlsCoreVerify.X86_64.Stages.validationLimit true = 8269444 := by decide +kernel
    have neg : BlsCoreVerify.X86_64.Stages.negateLimit = 206 := by decide +kernel
    have suffix : BlsHashToG2Point.X86_64.Stages.suffixBound = 274208731 := by decide +kernel
    have pair : BlsCoreVerify.X86_64.Stages.pairLimit = 79116982 := by decide +kernel
    rw [← parse, ← group, ← check, ← neg, ← suffix, ← pair]
    rfl
  have rounds : BlsAggregateKeys.X86_64.roundBound true = 8278640 := by decide +kernel
  have encoded : Stages.encodeLimit true = 502570 := by decide +kernel
  have entry := c.initial.entry.first
  have keys : BlsAggregateKeys.X86_64.list (launch true c.cpu) =
      c.info.layout.keys.keys (memory (launch true c.cpu)) :=
    (entry.landed.sum_entry (entry.data c.initial.entry)).keys
  change Stages.instructionBound c.info.hash c.cpu = _
  rw [Stages.instructionBound,BlsAggregateKeys.X86_64.instructionBound]
  rw [← rounds,← encoded,← core,← BlsAggregateKeys.Header.count_eq c.info.layout.keys (memory (launch true c.cpu)),← keys]
  rfl

end

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

example {base} (c : Call base) :
    c.cpu.regs.get .rdi = c.info.layout.keys.base ∧
    c.cpu.regs.get .rsi = c.info.msg.region.base ∧
    c.cpu.regs.get .rdx = c.info.layout.signature ∧
    c.cpu.regs.get .rcx = c.info.layout.work.base ∧
    c.cpu.regs.get .r8 = c.info.layout.valid ∧
    8184 + c.info.layout.msg.size ≤ c.info.layout.work.bytes ∧
    BlsAggregateKeys.Header.read (memory c.cpu) c.info.layout.keys.base = c.info.layout.keys ∧
    (stack c.cpu).size = 4024 ∧ 4024 ≤ (c.cpu.regs.get .rsp).toNat := by
  have r := c.initial.entry.regs
  have room := c.initial.entry.inputs
  exact ⟨r.key,r.message,r.signature,r.work,r.output,room.valid.capacity,c.initial.entry.data.header,rfl,room.room⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    Stages.Scheduled base c.info.context c.info.auth env 0 c.cpu log out := run

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ (c.cpu.regs.get .rsp) = (d.cpu.regs.get .rsp) ∧
    BlsXmd.X86_64.link c.cpu = BlsXmd.X86_64.link d.cpu ∧
    c.info.layout.keys.keys (memory c.cpu) = c.info.layout.keys.keys (memory d.cpu) ∧
    wire (c.info.layout.core (stack c.cpu)) (memory c.cpu) = wire (c.info.layout.core (stack d.cpu)) (memory d.cpu) := by
  have pub := same.2.2
  exact ⟨same.1,pub.sp,same.2.1,pub.keys,pub.sig⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    Crypto.BlsXmd.X86_64.Returned c.cpu out ∧ stablePlatform out = stablePlatform c.cpu :=
  ⟨h.abi,h.platform⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    (Crypto.X86_64.byteView out.mem).read64 c.info.layout.valid =
      (if EthLib.Cryptography.Bls.Signatures.fastAggregateVerify
        (c.info.layout.keys.keys (memory c.cpu)).toArray c.info.layout.msg
        (wire (c.info.layout.core (stack c.cpu)) (memory c.cpu)) then 1 else 0) ∧
    (∀ p, c.info.sc.protected p → ¬c.info.layout.work.Contains p → ¬c.info.layout.out.Contains p →
      ¬(stack c.cpu).full.Contains p → (Crypto.X86_64.byteView out.mem).cells p = (memory c.cpu).cells p) :=
  ⟨h.published.ethlib,fun p hit w o k => h.published.frame p hit
    (fun h => h.elim w (fun v => v.elim o k))⟩

end X86_64

end Crypto.BlsFastVerify
