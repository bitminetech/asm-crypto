import Proofs.KzgVerifyBlobKzgProofBatch.BlobRow
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseCall
import Proofs.KzgVerifyBlobKzgProof.ARMParseSite

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
open Arm64 (State)
open Crypto.Baseline (Region Authority)
open Crypto.Kzg.BlobToPoly.ARM64

def target (base : BitVec 64) := base - 6176#64

structure Entry (r : BlobRow) (base : BitVec 64) (cpu : State) : Prop where
  pc : cpu.pc = target base
  link : cpu.readReg64 .lr = base + 268#64
  input : cpu.readReg64 .x0 = r.source.base
  count : cpu.readReg64 .x1 = base + 7104#64
  output : cpu.readReg64 .x2 = r.poly.base
  room : 224 ≤ (cpu.sp).toNat
  away : (frameArea cpu).Disjoint r.scratch
  inputAway : (frameArea cpu).Disjoint r.input
  live : cpu.status = .Running

variable {r : BlobRow} {base : BitVec 64} {cpu t : State}

def Entry.invoke (h : Entry r base cpu) (v : r.Valid) (site : BlobVerifierSite (target base) cpu) :
    Invocation (target base) := by
  have dest := h.output
  have target : outputArea cpu 4096 = r.poly := by unfold outputArea; rw [dest]; rfl
  have input : inputArea cpu 4096 = r.source := by unfold inputArea; rw [h.input]; rfl
  have stackOut : (frameArea cpu).Disjoint (outputArea cpu 4096) := by
    rw [target]
    exact fun p hit => h.away p ⟨hit.1,v.buffer.inside p hit.2⟩
  exact {
    cpu := cpu
    n := 4096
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

theorem Entry.inputs (h : Entry r base cpu) (v : r.Valid) (site : BlobVerifierSite (target base) cpu) :
    BlobToPoly.ARM64.inputs (h.invoke v site) =
      ComputeCells.fields (inputVector (n := 4096) cpu.mem r.source.base) := by
  change ComputeCells.fields (inputVector (n := 4096) cpu.mem (cpu.readReg64 .x0)) = _
  rw [h.input]

theorem Entry.pair (h : Entry r base cpu) (k : Entry r base t) (v : r.Valid)
    (site : BlobVerifierSite (target base) cpu) (second : BlobVerifierSite (target base) t)
    (sp : cpu.sp = t.sp)
    (data : inputVector (n := 4096) cpu.mem r.source.base = inputVector (n := 4096) t.mem r.source.base) :
    ∃ x y events, SerialResult (h.invoke v site) x events ∧ SerialResult (k.invoke v second) y events := by
  apply serial_pair
  refine ⟨sp,h.output.trans k.output.symm,h.input.trans k.input.symm,h.count.trans k.count.symm,rfl,
    h.link.trans k.link.symm,?_⟩
  rw [h.inputs v site,k.inputs v second,data]

#print axioms Entry.invoke
#print axioms Entry.inputs
#print axioms Entry.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
