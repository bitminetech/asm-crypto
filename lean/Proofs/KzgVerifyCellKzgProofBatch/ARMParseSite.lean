import Proofs.KzgVerifyCellKzgProofBatch.CellRow
import Proofs.KzgVerifyCellKzgProofBatch.ARMPointBound
import Proofs.KzgVerifyBlobKzgProof.ARMParseSite

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State Program)
open Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrFromDigest (radixSquared)

structure CellVerifierSite (base : Word) (cpu : State) : Prop where
  count : countWord cpu = 64#64
  countAligned : (countArea cpu).base.toNat % 8 = 0
  loaded : ∀ image, (imageAt base image).CodeLoaded cpu.mem
  stackAligned : cpu.sp.toNat % 16 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  modulusAligned : (Child.constantsRegion (parserBase base)).base.toNat % 8 = 0
  radixAligned : (Child.radixRegion (parserBase base)).base.toNat % 8 = 0
  fixedValid : ∀ r ∈ fixedRegions base cpu, r.Valid
  stackFixed : ∀ r ∈ fixedRegions base cpu, (frameArea cpu).Disjoint r
  outputFixed : ∀ r ∈ fixedRegions base cpu, (outputArea cpu 64).Disjoint r
  stackReadable : ∀ p, (frameArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWritable : ∀ p, (frameArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWritable : ∀ p, (outputArea cpu 64).Contains p → cpu.mem.canWrite p 1 = true
  inputReadable : ∀ p, (inputArea cpu 64).Contains p → cpu.mem.canRead p 1 = true
  fixedReadable : ∀ r ∈ fixedRegions base cpu, ∀ p, r.Contains p → cpu.mem.canRead p 1 = true
  radixMatch : (readLimbs cpu.mem (Child.radixRegion (parserBase base)).base).value = radixSquared
  constantsMatch : readLimbs cpu.mem (Child.constantsRegion (parserBase base)).base = modulusWords
  inverseMatch : cpu.mem.read64 ((Child.constantsRegion (parserBase base)).base + 32#64) =
    BitVec.ofNat 64 negInverse

end Crypto.Kzg.BlobToPoly.ARM64

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Parse
open Arm64 (State)
open Crypto.Baseline (Region Authority)
open Crypto.Kzg.BlobToPoly.ARM64

def target (base : BitVec 64) := base - 9744#64

structure Entry (r : CellRow) (base : BitVec 64) (cpu : State) : Prop where
  pc : cpu.pc = target base
  link : cpu.readReg64 .lr = base + 540#64
  input : cpu.readReg64 .x0 = r.source.base
  count : cpu.readReg64 .x1 = base + 3520#64
  output : cpu.readReg64 .x2 = r.poly.base
  room : 224 ≤ (cpu.sp).toNat
  away : (frameArea cpu).Disjoint r.scratch
  inputAway : (frameArea cpu).Disjoint r.input
  live : cpu.status = .Running

variable {r : CellRow} {base : BitVec 64} {cpu t : State}

def Entry.invoke (h : Entry r base cpu) (v : r.Valid) (site : CellVerifierSite (target base) cpu) :
    Invocation (target base) := by
  have dest := h.output
  have target : outputArea cpu 64 = r.poly := by unfold outputArea; rw [dest]; rfl
  have input : inputArea cpu 64 = r.source := by unfold inputArea; rw [h.input]; rfl
  have stackOut : (frameArea cpu).Disjoint (outputArea cpu 64) := by
    rw [target]
    exact fun p hit => h.away p ⟨hit.1,v.buffer.inside p hit.2⟩
  exact {
    cpu := cpu
    n := 64
    pc := h.pc
    live := h.live
    count := site.count
    countAligned := site.countAligned
    loaded := site.loaded
    stackSpace := h.room
    stackAligned := site.stackAligned
    linkAligned := site.linkAligned
    outputAligned := by rw [dest];exact v.buffer.aligned
    modulusAligned := site.modulusAligned
    radixAligned := site.radixAligned
    outputValid := by rw [target];exact v.buffer.valid
    inputValid := by rw [input];exact v.slice.1
    fixedValid := site.fixedValid
    stackOutput := stackOut
    stackInput := by rw [input];exact fun p x => h.inputAway p ⟨x.1,v.slice.2 p x.2⟩
    outputInput := by rw [target,input];exact v.disjoint
    stackFixed := site.stackFixed
    outputFixed := site.outputFixed
    stackReadable := site.stackReadable
    stackWritable := site.stackWritable
    outputWritable := site.outputWritable
    inputReadable := site.inputReadable
    fixedReadable := site.fixedReadable
    radixMatch := site.radixMatch
    constantsMatch := site.constantsMatch
    inverseMatch := site.inverseMatch
  }

theorem Entry.inputs (h : Entry r base cpu) (v : r.Valid) (site : CellVerifierSite (target base) cpu) :
    BlobToPoly.ARM64.inputs (h.invoke v site) =
      ComputeVerifyCellKzgProofBatchChallenge.fields (inputVector (n := 64) cpu.mem r.source.base) := by
  change ComputeVerifyCellKzgProofBatchChallenge.fields (inputVector (n := 64) cpu.mem (cpu.readReg64 .x0)) = _
  rw [h.input]

theorem Entry.pair (h : Entry r base cpu) (k : Entry r base t) (v : r.Valid)
    (site : CellVerifierSite (target base) cpu) (second : CellVerifierSite (target base) t)
    (sp : cpu.sp = t.sp)
    (data : inputVector (n := 64) cpu.mem r.source.base = inputVector (n := 64) t.mem r.source.base) :
    ∃ x y events, SerialResult (h.invoke v site) x events ∧ SerialResult (k.invoke v second) y events := by
  apply serial_pair
  refine ⟨sp,h.output.trans k.output.symm,h.input.trans k.input.symm,h.count.trans k.count.symm,rfl,
    h.link.trans k.link.symm,?_⟩
  rw [h.inputs v site,k.inputs v second,data]

#print axioms Entry.invoke
#print axioms Entry.inputs
#print axioms Entry.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Parse
