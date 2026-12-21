import Proofs.KzgRecoverCellsAndKzgProofs.CellRow
import Proofs.KzgVerifyCellKzgProofBatch.X86ParseSite

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Parse
open X86
open Crypto.Baseline (Region Authority)
open Crypto.Kzg.BlobToPoly.X86_64

def target (base : BitVec 64) := base - 14784#64

open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse (parserAuthority ParserGrant)

structure Entry (r : CellRow) (base : BitVec 64) (cpu : Cpu) : Prop where
  pc : cpu.rip = target base
  link : cpu.mem.readSize .q (cpu.regs.get .rsp) = base + 218#64
  input : cpu.regs.get .rdi = r.source.base
  count : cpu.regs.get .rsi = base + 1440#64
  output : cpu.regs.get .rdx = r.poly.base
  room : 200 ≤ (cpu.regs.get .rsp).toNat
  away : (stackArea cpu).Disjoint r.scratch
  inputAway : (stackArea cpu).Disjoint r.input
  live : cpu.ms = none

variable {r : CellRow} {base : BitVec 64} {cpu t : Cpu} {authority other : Authority}

def Entry.invoke (h : Entry r base cpu) (v : r.Valid) (site : ParserGrant (target base) cpu authority) :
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
    authority := parserAuthority (Parse.target base) cpu authority
    pc := h.pc
    live := h.live
    count := site.count
    countAlign := site.countAlign
    image := site.image
    codeExec := site.codeExec
    stackRoom := h.room
    stackAlign := site.stackAlign
    outputAlign := by rw [dest];exact v.buffer.aligned
    radixAlign := site.radixAlign
    poolAlign := site.poolAlign
    linkCanonical := site.linkCanonical
    inputValid := by rw [input];exact v.slice.1
    outputValid := by rw [target];exact v.buffer.valid
    fixedValid := site.fixedValid
    stackFixed := site.stackFixed
    outputFixed := site.outputFixed
    stackOutput := stackOut
    stackInput := by rw [input];exact fun p x => h.inputAway p ⟨x.1,v.slice.2 p x.2⟩
    outputInput := by rw [target,input];exact v.disjoint
    readable := site.readable
    writable := site.writable
    radixImage := site.radixImage
    modulusImage := site.modulusImage
    inverseImage := site.inverseImage
    code := site.code
    permissions := site.permissions
  }

theorem Entry.inputs (h : Entry r base cpu) (v : r.Valid) (site : ParserGrant (target base) cpu authority) :
    BlobToPoly.X86_64.inputs (h.invoke v site) =
      ComputeVerifyCellKzgProofBatchChallenge.fields (inputVector (n := 64) cpu.mem r.source.base) := by
  change ComputeVerifyCellKzgProofBatchChallenge.fields (inputVector (n := 64) cpu.mem (cpu.regs.get .rdi)) = _
  rw [h.input]

theorem Entry.pair (h : Entry r base cpu) (k : Entry r base t) (v : r.Valid)
    (site : ParserGrant (target base) cpu authority) (second : ParserGrant (target base) t other)
    (sp : cpu.regs.get .rsp = t.regs.get .rsp)
    (data : inputVector (n := 64) cpu.mem r.source.base = inputVector (n := 64) t.mem r.source.base) :
    ∃ x y events, SerialResult (h.invoke v site) x events ∧ SerialResult (k.invoke v second) y events := by
  apply serial_pair
  refine ⟨sp,h.output.trans k.output.symm,h.input.trans k.input.symm,h.count.trans k.count.symm,rfl,
    h.link.trans k.link.symm,?_⟩
  rw [h.inputs v site,k.inputs v second,data]

#print axioms Entry.invoke
#print axioms Entry.inputs
#print axioms Entry.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Parse
