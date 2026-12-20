import Proofs.KzgVerifyBlobKzgProofBatch.BlobRow
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseCall
import Proofs.KzgVerifyBlobKzgProof.RISCVParseSite

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region Authority)
open Crypto.Kzg.BlobToPoly.RISCV64

def target (base : BitVec 64) := base - 5344#64

structure Entry (r : BlobRow) (base : BitVec 64) (cpu : CPU) : Prop where
  pc : cpu.pc = target base
  link : cpu.reg 1#5 = base + 218#64
  input : cpu.reg 10#5 = r.source.base
  count : cpu.reg 11#5 = base + 5080#64
  output : cpu.reg 12#5 = r.poly.base
  room : 336 ≤ (cpu.reg 2#5).toNat
  away : (stackArea cpu).Disjoint r.scratch
  inputAway : (stackArea cpu).Disjoint r.input

variable {r : BlobRow} {base : BitVec 64} {cpu t : CPU}

def Entry.invoke (h : Entry r base cpu) (v : r.Valid) (site : BlobVerifierSite (target base) cpu) :
    Invocation (target base) := by
  have dest := h.output
  have target : outputArea cpu 4096 = r.poly := by unfold outputArea; rw [dest]; rfl
  have input : inputArea cpu 4096 = r.source := by unfold inputArea; rw [h.input]; rfl
  have stackOut : (stackArea cpu).Disjoint (outputArea cpu 4096) := by
    rw [target]
    exact fun p hit => h.away p ⟨hit.1,v.buffer.inside p hit.2⟩
  exact {
    cpu := cpu
    n := 4096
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

theorem Entry.inputs (h : Entry r base cpu) (v : r.Valid) (site : BlobVerifierSite (target base) cpu) :
    BlobToPoly.RISCV64.inputs (h.invoke v site) =
      ComputeCells.fields (inputVector (n := 4096) cpu.mem r.source.base) := by
  change ComputeCells.fields (inputVector (n := 4096) cpu.mem (cpu.reg 10#5)) = _
  rw [h.input]

theorem Entry.pair (h : Entry r base cpu) (k : Entry r base t) (v : r.Valid)
    (site : BlobVerifierSite (target base) cpu) (second : BlobVerifierSite (target base) t)
    (sp : cpu.reg 2#5 = t.reg 2#5)
    (data : inputVector (n := 4096) cpu.mem r.source.base = inputVector (n := 4096) t.mem r.source.base) :
    ∃ x y events, SerialResult (h.invoke v site) x events ∧ SerialResult (k.invoke v second) y events := by
  apply serial_pair
  refine ⟨sp,h.output.trans k.output.symm,h.input.trans k.input.symm,h.count.trans k.count.symm,rfl,
    h.link.trans k.link.symm,?_⟩
  rw [h.inputs v site,k.inputs v second,data]

#print axioms Entry.invoke
#print axioms Entry.inputs
#print axioms Entry.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse
