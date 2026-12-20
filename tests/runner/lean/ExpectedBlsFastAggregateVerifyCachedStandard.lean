import Proofs.BlsFastAggregateVerifyCachedEqual
import Reference.BlsFastAggregateVerifyCached

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

open Crypto.Baseline
open Crypto.X86_64.SHA (stablePlatform)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsCoreVerifyPoint (wire)

namespace Crypto.BlsFastAggregateVerifyCached

namespace ARM64
open Stages

example : Stateless.Equal specification.requirements := bls_fast_aggregate_verify_cached.equal

example {base} (c : Call base) (bad : ¬c.info.layout.fits) :
    specification.stepBound c = 36 := by
  change Stages.instructionBound c.info.hash = _
  rw [Stages.instructionBound,dif_neg bad]

example {base} (c : Call base) (fit : c.info.layout.fits) :
    specification.stepBound c =
      46 + c.info.layout.table.indices.length * 8569229 + (704636 + (10379054 + (111 + (6 + (23 + (c.info.hash fit).plan.workerCost + 227377351 + 7) + 2 + 66509387))) + 8 + 57) := by
  change Stages.instructionBound c.info.hash = _
  rw [Stages.instructionBound,dif_pos fit]
  have rounds : Stages.roundBound = 8569229 := by decide +kernel
  have parse : BlsCoreVerifyPoint.ARM64.Stages.parseLimit = 704636 := by decide +kernel
  have group : BlsCoreVerifyPoint.ARM64.Stages.groupLimit = 10379054 := by decide +kernel
  have neg : BlsCoreVerifyPoint.ARM64.Stages.negateLimit = 111 := by decide +kernel
  have suffix : BlsHashToG2Point.ARM64.Stages.suffixBound = 227377351 := by decide +kernel
  have pair : BlsCoreVerifyPoint.ARM64.Stages.pairLimit = 66509387 := by decide +kernel
  rw [← parse, ← group, ← neg, ← suffix, ← pair]
  rw [← rounds]
  rfl

example {base} (c : Call base) :
    c.cpu.pc = base ∧
    c.cpu.readReg64 .x0 = c.info.layout.table.keys ∧
    c.cpu.readReg64 .x1 = c.info.layout.table.list.base ∧
    c.cpu.readReg64 .x2 = c.info.layout.table.cache.base ∧
    c.cpu.readReg64 .x3 = c.info.msg.region.base ∧
    c.cpu.readReg64 .x4 = c.info.layout.signature ∧
    c.cpu.readReg64 .x5 = c.info.layout.scratch.base ∧
    c.cpu.readReg64 .x6 = c.info.layout.output ∧
    8 ≤ c.info.layout.scratch.bytes ∧
    (memory c.cpu).read64 c.info.layout.scratch.base = BitVec.ofNat 64 c.info.layout.scratch.bytes ∧
    (stack c.cpu).size = 4352 ∧ 4352 ≤ c.cpu.sp.toNat := by
  have r := c.initial.entry.regs
  have room := c.initial.entry.inputs
  exact ⟨r.pc,r.key,r.indices,r.cache,r.message,r.signature,r.work,r.output,
    room.valid.header,c.initial.entry.data.capacity,rfl,room.room⟩

example {base} (c : Call base) (fit : c.info.layout.fits) :
    c.info.layout.table.Encoding (c.info.layout.table.keyAt (memory c.cpu))
      (c.info.layout.table.entryAt (memory c.cpu)) (memory c.cpu) ∧
    ValidCache c.info.layout.table.count (c.info.layout.table.entryAt (memory c.cpu)) :=
  ⟨(c.initial.listing fit).table,c.valid⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State)
    (run : specification.scheduled c env log out) :
    Crypto.BlsXmd.ARM64.Schedule (Stages.image base c.info.context) env c.info.context.image.fast
      c.info.context.sha Crypto.Kzg.FrPow.ARM64.modelStep (Crypto.Kzg.FrPow.ARM64.modelEnvironment env)
      0 ⟨c.cpu,c.fpcr⟩ log out := run

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ c.cpu.sp = d.cpu.sp ∧
    c.cpu.readReg64 .lr = d.cpu.readReg64 .lr ∧
    Selected (c.info.layout.table.keyAt (memory c.cpu)) (c.info.layout.table.keyAt (memory d.cpu))
      c.info.layout.table.count c.info.layout.table.indices ∧
    SameHits (c.info.layout.table.keyAt (memory c.cpu)) c.info.layout.table.count c.info.layout.table.indices
      (c.info.layout.table.entryAt (memory c.cpu)) (c.info.layout.table.entryAt (memory d.cpu)) ∧
    wire (c.info.layout.core (stack c.cpu)) (memory c.cpu) = wire (c.info.layout.core (stack d.cpu)) (memory d.cpu) := by
  have pub := same.2
  exact ⟨same.1,pub.sp,pub.link,pub.key,pub.hits,pub.sig⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.pc = c.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
    Crypto.BlsXmd.ARM64.ProfileABI c.info.context.image.fast c.cpu out.cpu ∧ out.fpcr = c.fpcr :=
  ⟨h.returned,h.live,h.abi,h.fpcr⟩

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State) (h : specification.result c out) :
    out.cpu.readReg64 .x0 = (if c.info.layout.scratch.bytes < 8192 + c.info.layout.msg.size then 1 else 0) ∧
    (c.info.layout.fits → out.cpu.readReg64 .x0 = 0) ∧
    (¬c.info.layout.fits → out.cpu.readReg64 .x0 = 1) ∧
    (out.cpu.readReg64 .x0 = 0 → out.cpu.mem.read64 c.info.layout.output =
      (if (if c.info.layout.table.indices.all (fun i => decide (i < c.info.layout.table.count)) then
          EthLib.Cryptography.Bls.Signatures.fastAggregateVerify
            (c.info.layout.table.indices.map (c.info.layout.table.keyAt (memory c.cpu))).toArray
            c.info.layout.msg (wire (c.info.layout.core (stack c.cpu)) (memory c.cpu)) else false) then 1 else 0)) ∧
    (∀ i, c.info.layout.table.reads i → c.info.layout.table.entryAt out.cpu.mem i =
      finalCache (c.info.layout.table.keyAt (memory c.cpu)) c.info.layout.table.indices
        c.info.layout.table.count c.info.layout.msg c.info.layout.scratch.bytes
        (c.info.layout.table.entryAt (memory c.cpu)) i) ∧
    (∀ i, c.info.layout.table.reads i → (c.info.layout.table.entryAt out.cpu.mem i).Valid) ∧
    (out.cpu.readReg64 .x0 ≠ 0 → ∀ p, c.info.sc.protected p → ¬(stack c.cpu).full.Contains p →
      out.cpu.mem.cells p = (memory c.cpu).cells p) ∧
    out.cpu.mem.read64 c.info.layout.scratch.base = (memory c.cpu).read64 c.info.layout.scratch.base ∧
    (∀ p, c.info.sc.protected p → ¬(stack c.cpu).full.Contains p → ¬c.info.layout.table.visited p →
      ¬c.info.layout.out.Contains p → ¬c.info.layout.work.Contains p → out.cpu.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.status,h.published.sufficient,h.published.insufficient,h.published.ethlib,
    h.published.slots,h.published.valid,h.published.failure,h.published.header,h.published.frame⟩

end ARM64

namespace RISCV64
open Stages

example : Stateless.Equal specification.requirements := bls_fast_aggregate_verify_cached.equal

example {base} (c : Call base) (bad : ¬c.info.layout.fits) :
    specification.stepBound c = 36 := by
  change Stages.instructionBound c.info.hash = _
  rw [Stages.instructionBound,dif_neg bad]

example {base} (c : Call base) (fit : c.info.layout.fits) :
    specification.stepBound c =
      138 + c.info.layout.table.indices.length * 16664925 + (3224960 + (23863011 + (362 + (7 + (31 + (c.info.hash fit).plan.workerCost + 521987561 + 15) + 2 + 164432722))) + 15 + 57) := by
  change Stages.instructionBound c.info.hash = _
  rw [Stages.instructionBound,dif_pos fit]
  have rounds : Stages.roundBound = 16664925 := by decide +kernel
  have parse : BlsCoreVerifyPoint.RISCV64.Stages.parseLimit = 3224960 := by decide +kernel
  have group : BlsCoreVerifyPoint.RISCV64.Stages.groupLimit = 23863011 := by decide +kernel
  have neg : BlsCoreVerifyPoint.RISCV64.Stages.negateLimit = 362 := by decide +kernel
  have suffix : BlsHashToG2Point.RISCV64.Stages.suffixBound = 521987561 := by decide +kernel
  have pair : BlsCoreVerifyPoint.RISCV64.Stages.pairLimit = 164432722 := by decide +kernel
  rw [← parse, ← group, ← neg, ← suffix, ← pair]
  rw [← rounds]
  rfl

example {base} (c : Call base) :
    c.cpu.pc = base ∧
    c.cpu.reg 10#5 = c.info.layout.table.keys ∧
    c.cpu.reg 11#5 = c.info.layout.table.list.base ∧
    c.cpu.reg 12#5 = c.info.layout.table.cache.base ∧
    c.cpu.reg 13#5 = c.info.msg.region.base ∧
    c.cpu.reg 14#5 = c.info.layout.signature ∧
    c.cpu.reg 15#5 = c.info.layout.scratch.base ∧
    c.cpu.reg 16#5 = c.info.layout.output ∧
    8 ≤ c.info.layout.scratch.bytes ∧
    (memory c.cpu).read64 c.info.layout.scratch.base = BitVec.ofNat 64 c.info.layout.scratch.bytes ∧
    (stack c.cpu).size = 4480 ∧ 4480 ≤ (c.cpu.reg 2).toNat := by
  have r := c.initial.entry.regs
  have room := c.initial.entry.inputs
  exact ⟨r.pc,r.key,r.indices,r.cache,r.message,r.signature,r.work,r.output,
    room.valid.header,c.initial.entry.data.capacity,rfl,room.room⟩

example {base} (c : Call base) (fit : c.info.layout.fits) :
    c.info.layout.table.Encoding (c.info.layout.table.keyAt (memory c.cpu))
      (c.info.layout.table.entryAt (memory c.cpu)) (memory c.cpu) ∧
    ValidCache c.info.layout.table.count (c.info.layout.table.entryAt (memory c.cpu)) :=
  ⟨(c.initial.listing fit).table,c.valid⟩

example {base} (c : Call base) (env : c.Environment) (log : BlsCoreVerify.RISCV64.Stages.Log) (out : Crypto.RISCV64.CPU)
    (run : specification.scheduled c env log out) :
    ∃ final,
      BlsCoreVerify.RISCV64.Stages.Scheduled env.toAmbient 0 env.machine c.cpu log final out ∧
      Crypto.RISCV64.SailPort.StateAgrees final out ∧ Crypto.RISCV64.SailPort.SystemRegistersAgree env.machine final := run

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ (c.cpu.reg 2) = (d.cpu.reg 2) ∧
    c.cpu.reg 1 = d.cpu.reg 1 ∧
    Selected (c.info.layout.table.keyAt (memory c.cpu)) (c.info.layout.table.keyAt (memory d.cpu))
      c.info.layout.table.count c.info.layout.table.indices ∧
    SameHits (c.info.layout.table.keyAt (memory c.cpu)) c.info.layout.table.count c.info.layout.table.indices
      (c.info.layout.table.entryAt (memory c.cpu)) (c.info.layout.table.entryAt (memory d.cpu)) ∧
    wire (c.info.layout.core (stack c.cpu)) (memory c.cpu) = wire (c.info.layout.core (stack d.cpu)) (memory d.cpu) := by
  have pub := same.2.2
  exact ⟨same.1,pub.sp,same.2.1,pub.key,pub.hits,pub.sig⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.pc = c.cpu.reg 1 ∧ Crypto.BlsXmd.RISCV64.ABI c.cpu out :=
  ⟨h.returned,h.abi⟩

example {base} (c : Call base) (out : Crypto.RISCV64.CPU) (h : specification.result c out) :
    out.reg 10#5 = (if c.info.layout.scratch.bytes < 8192 + c.info.layout.msg.size then 1 else 0) ∧
    (c.info.layout.fits → out.reg 10#5 = 0) ∧
    (¬c.info.layout.fits → out.reg 10#5 = 1) ∧
    (out.reg 10#5 = 0 → out.mem.read64 c.info.layout.output =
      (if (if c.info.layout.table.indices.all (fun i => decide (i < c.info.layout.table.count)) then
          EthLib.Cryptography.Bls.Signatures.fastAggregateVerify
            (c.info.layout.table.indices.map (c.info.layout.table.keyAt (memory c.cpu))).toArray
            c.info.layout.msg (wire (c.info.layout.core (stack c.cpu)) (memory c.cpu)) else false) then 1 else 0)) ∧
    (∀ i, c.info.layout.table.reads i → c.info.layout.table.entryAt out.mem i =
      finalCache (c.info.layout.table.keyAt (memory c.cpu)) c.info.layout.table.indices
        c.info.layout.table.count c.info.layout.msg c.info.layout.scratch.bytes
        (c.info.layout.table.entryAt (memory c.cpu)) i) ∧
    (∀ i, c.info.layout.table.reads i → (c.info.layout.table.entryAt out.mem i).Valid) ∧
    (out.reg 10#5 ≠ 0 → ∀ p, c.info.sc.protected p → ¬(stack c.cpu).full.Contains p →
      out.mem.cells p = (memory c.cpu).cells p) ∧
    out.mem.read64 c.info.layout.scratch.base = (memory c.cpu).read64 c.info.layout.scratch.base ∧
    (∀ p, c.info.sc.protected p → ¬(stack c.cpu).full.Contains p → ¬c.info.layout.table.visited p →
      ¬c.info.layout.out.Contains p → ¬c.info.layout.work.Contains p → out.mem.cells p = (memory c.cpu).cells p) :=
  ⟨h.published.status,h.published.sufficient,h.published.insufficient,h.published.ethlib,
    h.published.slots,h.published.valid,h.published.failure,h.published.header,h.published.frame⟩

end RISCV64

namespace X86_64
open Stages

example : Stateless.Equal (@specification ⟨false⟩).requirements := bls_fast_aggregate_verify_cached.equal
example : Stateless.Equal (@specification ⟨true⟩).requirements := ADX.bls_fast_aggregate_verify_cached.equal

section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨false⟩

example {base} (c : Call base) (bad : ¬c.info.layout.fits) :
    specification.stepBound c = 36 := by
  change Stages.instructionBound c.info.hash = _
  rw [Stages.instructionBound,dif_neg bad]

example {base} (c : Call base) (fit : c.info.layout.fits) :
    specification.stepBound c =
      67 + c.info.layout.table.indices.length * 11704889 + (1595626 + (15888943 + (285 + (6 + (21 + (c.info.hash fit).plan.workerCost + 360595591 + 8) + 2 + 108803932))) + 8 + 57) := by
  change Stages.instructionBound c.info.hash = _
  rw [Stages.instructionBound,dif_pos fit]
  have rounds : Stages.roundBound false = 11704889 := by decide +kernel
  have parse : BlsCoreVerifyPoint.X86_64.Stages.parseLimit false = 1595626 := by decide +kernel
  have group : BlsCoreVerifyPoint.X86_64.Stages.groupLimit false = 15888943 := by decide +kernel
  have neg : BlsCoreVerifyPoint.X86_64.Stages.negateLimit = 285 := by decide +kernel
  have suffix : BlsHashToG2Point.X86_64.Stages.suffixBound = 360595591 := by decide +kernel
  have pair : BlsCoreVerifyPoint.X86_64.Stages.pairLimit = 108803932 := by decide +kernel
  rw [← parse, ← group, ← neg, ← suffix, ← pair]
  rw [← rounds]
  rfl

end

section
local instance : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨true⟩

example {base} (c : Call base) (bad : ¬c.info.layout.fits) :
    specification.stepBound c = 36 := by
  change Stages.instructionBound c.info.hash = _
  rw [Stages.instructionBound,dif_neg bad]

example {base} (c : Call base) (fit : c.info.layout.fits) :
    specification.stepBound c =
      67 + c.info.layout.table.indices.length * 8278763 + (1594072 + (11595685 + (285 + (6 + (21 + (c.info.hash fit).plan.workerCost + 274208731 + 8) + 2 + 79116982))) + 8 + 57) := by
  change Stages.instructionBound c.info.hash = _
  rw [Stages.instructionBound,dif_pos fit]
  have rounds : Stages.roundBound true = 8278763 := by decide +kernel
  have parse : BlsCoreVerifyPoint.X86_64.Stages.parseLimit true = 1594072 := by decide +kernel
  have group : BlsCoreVerifyPoint.X86_64.Stages.groupLimit true = 11595685 := by decide +kernel
  have neg : BlsCoreVerifyPoint.X86_64.Stages.negateLimit = 285 := by decide +kernel
  have suffix : BlsHashToG2Point.X86_64.Stages.suffixBound = 274208731 := by decide +kernel
  have pair : BlsCoreVerifyPoint.X86_64.Stages.pairLimit = 79116982 := by decide +kernel
  rw [← parse, ← group, ← neg, ← suffix, ← pair]
  rw [← rounds]
  rfl

end

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

example {base} (c : Call base) :
    c.cpu.rip = base ∧
    c.cpu.regs.get .rdi = c.info.layout.table.keys ∧
    c.cpu.regs.get .rsi = c.info.layout.table.list.base ∧
    c.cpu.regs.get .rdx = c.info.layout.table.cache.base ∧
    c.cpu.regs.get .rcx = c.info.msg.region.base ∧
    c.cpu.regs.get .r8 = c.info.layout.signature ∧
    c.cpu.regs.get .r9 = c.info.layout.scratch.base ∧
    c.cpu.mem.readSize .q (c.cpu.regs.get .rsp + 8#64) = c.info.layout.output ∧
    8 ≤ c.info.layout.scratch.bytes ∧
    (memory c.cpu).read64 c.info.layout.scratch.base = BitVec.ofNat 64 c.info.layout.scratch.bytes ∧
    (stack c.cpu).size = 4152 ∧ 4152 ≤ (c.cpu.regs.get .rsp).toNat := by
  have r := c.initial.entry.regs
  have room := c.initial.entry.inputs
  exact ⟨r.pc,r.key,r.indices,r.cache,r.message,r.signature,r.work,r.output,
    room.valid.header,c.initial.entry.data.capacity,rfl,room.room⟩

example {base} (c : Call base) (fit : c.info.layout.fits) :
    c.info.layout.table.Encoding (c.info.layout.table.keyAt (memory c.cpu))
      (c.info.layout.table.entryAt (memory c.cpu)) (memory c.cpu) ∧
    ValidCache c.info.layout.table.count (c.info.layout.table.entryAt (memory c.cpu)) :=
  ⟨(c.initial.listing fit).table,c.valid⟩

example {base} (c : Call base) (env : c.Environment) (log : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env log out) :
    Stages.Scheduled base c.info.context c.info.auth env 0 c.cpu log out := run

example {base} (c d : Call base) (same : specification.samePublic c d) :
    c.info = d.info ∧ (c.cpu.regs.get .rsp) = (d.cpu.regs.get .rsp) ∧
    BlsXmd.X86_64.link c.cpu = BlsXmd.X86_64.link d.cpu ∧
    Selected (c.info.layout.table.keyAt (memory c.cpu)) (c.info.layout.table.keyAt (memory d.cpu))
      c.info.layout.table.count c.info.layout.table.indices ∧
    SameHits (c.info.layout.table.keyAt (memory c.cpu)) c.info.layout.table.count c.info.layout.table.indices
      (c.info.layout.table.entryAt (memory c.cpu)) (c.info.layout.table.entryAt (memory d.cpu)) ∧
    wire (c.info.layout.core (stack c.cpu)) (memory c.cpu) = wire (c.info.layout.core (stack d.cpu)) (memory d.cpu) := by
  have pub := same.2.2
  exact ⟨same.1,pub.sp,same.2.1,pub.key,pub.hits,pub.sig⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    Crypto.BlsXmd.X86_64.Returned c.cpu out ∧ stablePlatform out = stablePlatform c.cpu :=
  ⟨h.abi,h.platform⟩

example {base} (c : Call base) (out : X86.Cpu) (h : specification.result c out) :
    out.regs.get .rax = (if c.info.layout.scratch.bytes < 8192 + c.info.layout.msg.size then 1 else 0) ∧
    (c.info.layout.fits → out.regs.get .rax = 0) ∧
    (¬c.info.layout.fits → out.regs.get .rax = 1) ∧
    (out.regs.get .rax = 0 → (Crypto.X86_64.byteView out.mem).read64 c.info.layout.output =
      (if (if c.info.layout.table.indices.all (fun i => decide (i < c.info.layout.table.count)) then
          EthLib.Cryptography.Bls.Signatures.fastAggregateVerify
            (c.info.layout.table.indices.map (c.info.layout.table.keyAt (memory c.cpu))).toArray
            c.info.layout.msg (wire (c.info.layout.core (stack c.cpu)) (memory c.cpu)) else false) then 1 else 0)) ∧
    (∀ i, c.info.layout.table.reads i → c.info.layout.table.entryAt (Crypto.X86_64.byteView out.mem) i =
      finalCache (c.info.layout.table.keyAt (memory c.cpu)) c.info.layout.table.indices
        c.info.layout.table.count c.info.layout.msg c.info.layout.scratch.bytes
        (c.info.layout.table.entryAt (memory c.cpu)) i) ∧
    (∀ i, c.info.layout.table.reads i → (c.info.layout.table.entryAt (Crypto.X86_64.byteView out.mem) i).Valid) ∧
    (out.regs.get .rax ≠ 0 → ∀ p, c.info.sc.protected p → ¬(stack c.cpu).full.Contains p →
      (Crypto.X86_64.byteView out.mem).cells p = (memory c.cpu).cells p) ∧
    (Crypto.X86_64.byteView out.mem).read64 c.info.layout.scratch.base = (memory c.cpu).read64 c.info.layout.scratch.base ∧
    (∀ p, c.info.sc.protected p → ¬(stack c.cpu).full.Contains p → ¬c.info.layout.table.visited p →
      ¬c.info.layout.out.Contains p → ¬c.info.layout.work.Contains p → (Crypto.X86_64.byteView out.mem).cells p = (memory c.cpu).cells p) :=
  ⟨h.published.status,h.published.sufficient,h.published.insufficient,h.published.ethlib,
    h.published.slots,h.published.valid,h.published.failure,h.published.header,h.published.frame⟩

end X86_64

end Crypto.BlsFastAggregateVerifyCached
