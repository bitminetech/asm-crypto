import Proofs.KzgVerifyCellKzgProofBatch.CellRow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointBound
import Proofs.KzgVerifyBlobKzgProof.RISCVParseSite

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

structure CellVerifierSite (base : Addr) (cpu : CPU) : Prop where
  count : countWord cpu = 64#64
  countAlign : (countArea cpu).base.toNat % 8 = 0
  countValid : (countArea cpu).Valid
  countRead : ∀ p, (countArea cpu).Contains p → cpu.mem.canRead p 1 = true
  images : ∀ i : Image, loaded i.bytes (i.address base) cpu
  imageValid : ∀ i : Image, (imageArea base i).Valid
  executable : ∀ i : Image, cpu.mem.canExec (i.address base) (imageArea base i).bytes = true
  codeAlign : ∀ i : Image, (i.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  poolAlign : (poolArea base).base.toNat % 8 = 0
  radixAlign : (radixArea base).base.toNat % 8 = 0
  poolValid : (poolArea base).Valid
  radixValid : (radixArea base).Valid
  separated : ∀ p, (scope base cpu 64).shared p → ¬(scope base cpu 64).exclusive p
  stackRead : ∀ p, (stackArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputArea cpu 64).Contains p → cpu.mem.canWrite p 1 = true
  inputRead : ∀ p, (inputArea cpu 64).Contains p → cpu.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  radixRead : ∀ p, (radixArea base).Contains p → cpu.mem.canRead p 1 = true
  radix : (readLimbs cpu.mem (radixArea base).base).value = radixSquared
  constants : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverse : cpu.mem.read64 ((poolArea base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

end Crypto.Kzg.BlobToPoly.RISCV64

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Parse
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region Authority)
open Crypto.Kzg.BlobToPoly.RISCV64

def target (base : BitVec 64) := base - 9008#64

structure Entry (r : CellRow) (base : BitVec 64) (cpu : CPU) : Prop where
  pc : cpu.pc = target base
  link : cpu.reg 1#5 = base + 382#64
  input : cpu.reg 10#5 = r.source.base
  count : cpu.reg 11#5 = base + 1400#64
  output : cpu.reg 12#5 = r.poly.base
  room : 336 ≤ (cpu.reg 2#5).toNat
  away : (stackArea cpu).Disjoint r.scratch
  inputAway : (stackArea cpu).Disjoint r.input

variable {r : CellRow} {base : BitVec 64} {cpu t : CPU}

def Entry.invoke (h : Entry r base cpu) (v : r.Valid) (site : CellVerifierSite (target base) cpu) :
    Invocation (target base) := by
  have dest := h.output
  have target : outputArea cpu 64 = r.poly := by unfold outputArea; rw [dest]; rfl
  have input : inputArea cpu 64 = r.source := by unfold inputArea; rw [h.input]; rfl
  have stackOut : (stackArea cpu).Disjoint (outputArea cpu 64) := by
    rw [target]
    exact fun p hit => h.away p ⟨hit.1,v.buffer.inside p hit.2⟩
  exact {
    cpu := cpu
    n := 64
    pc := h.pc
    count := site.count
    countAlign := site.countAlign
    countValid := site.countValid
    countRead := site.countRead
    images := site.images
    imageValid := site.imageValid
    executable := site.executable
    codeAlign := site.codeAlign
    stackAlign := site.stackAlign
    returnAlign := site.returnAlign
    outputAlign := by rw [dest];exact v.buffer.aligned
    poolAlign := site.poolAlign
    radixAlign := site.radixAlign
    stackRoom := h.room
    outputValid := by rw [target];exact v.buffer.valid
    inputValid := by rw [input];exact v.slice.1
    poolValid := site.poolValid
    radixValid := site.radixValid
    stackOutput := stackOut
    separated := site.separated
    stackRead := site.stackRead
    stackWrite := site.stackWrite
    outputWrite := site.outputWrite
    inputRead := site.inputRead
    poolRead := site.poolRead
    radixRead := site.radixRead
    radix := site.radix
    constants := site.constants
    inverse := site.inverse
  }

theorem Entry.inputs (h : Entry r base cpu) (v : r.Valid) (site : CellVerifierSite (target base) cpu) :
    BlobToPoly.RISCV64.inputs (h.invoke v site) =
      ComputeVerifyCellKzgProofBatchChallenge.fields (inputVector (n := 64) cpu.mem r.source.base) := by
  change ComputeVerifyCellKzgProofBatchChallenge.fields (inputVector (n := 64) cpu.mem (cpu.reg 10#5)) = _
  rw [h.input]

theorem Entry.pair (h : Entry r base cpu) (k : Entry r base t) (v : r.Valid)
    (site : CellVerifierSite (target base) cpu) (second : CellVerifierSite (target base) t)
    (sp : cpu.reg 2#5 = t.reg 2#5)
    (data : inputVector (n := 64) cpu.mem r.source.base = inputVector (n := 64) t.mem r.source.base) :
    ∃ x y events, SerialResult (h.invoke v site) x events ∧ SerialResult (k.invoke v second) y events := by
  apply serial_pair
  refine ⟨sp,h.output.trans k.output.symm,h.input.trans k.input.symm,h.count.trans k.count.symm,rfl,
    h.link.trans k.link.symm,?_⟩
  rw [h.inputs v site,k.inputs v second,data]

#print axioms Entry.invoke
#print axioms Entry.inputs
#print axioms Entry.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Parse
