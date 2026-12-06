import Proofs.KzgCellChallenge.X86IndexData
import Proofs.KzgCellChallenge.X86CopyTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (copySteps copyEvents)

def payloadStride (proof : Bool) : Nat := if proof then 48 else 2048
def payloadSlot (proof : Bool) : Nat := if proof then 48 else 40
def recordPayload (proof : Bool) : CopySite := if proof then .proof else .cell

def payloadOffset (args : Inputs) (i : Nat) (proof : Bool) :=
  recordOffset args i + (if proof then 2064 else 16)

def payloadRegion {args : Inputs} (layout : args.Layout) (proof : Bool) : Region :=
  if proof then ⟨layout.proofs, 48 * args.entries.size⟩ else ⟨layout.cells, 2048 * args.entries.size⟩

def payloadBytes {args : Inputs} (i : Fin args.entries.size) (proof : Bool) : ByteArray :=
  if proof then ⟨args.entries[i].proof.toArray⟩ else ⟨(encodeCell args.entries[i].evaluations).toArray⟩

theorem payload_size {args : Inputs} (i : Fin args.entries.size) (proof : Bool) :
    (payloadBytes i proof).size = payloadStride proof := by
  cases proof <;> simp [payloadBytes, payloadStride, ByteArray.size]
  decide +kernel

theorem payload_member {image : Image} {base : Val} (c : Invocation image base) (proof : Bool) :
    payloadRegion c.request proof ∈ shared c.request (codeRegions image base c.cpu) := by
  apply List.mem_append_left
  cases proof <;> simp [payloadRegion, RequestLayout.shared]

theorem payload_span {image : Image} {base : Val} {c : Invocation image base}
    (i : Fin c.args.entries.size) (proof : Bool) :
    ByteSpan (byteView c.cpu.mem) ((payloadRegion c.request proof).base + BitVec.ofNat 64 (payloadStride proof * i.val))
      (payloadBytes i proof) := by
  intro j
  rw [getElem!_pos (payloadBytes i proof) j.val j.isLt, BitVec.add_assoc, ← BitVec.ofNat_add]
  have fits : j.val < payloadStride proof := payload_size i proof ▸ j.isLt
  cases proof
  · exact c.encoded.cell i ⟨j.val, fits⟩
  · exact c.encoded.proof i ⟨j.val, fits⟩

def payloadStart (proof : Bool) (s : Cpu) : Cpu := run (if proof then prepareProof else preparePayload) s
def payloadCopied (proof : Bool) (s : Cpu) : Cpu := copySteps s ((recordPayload proof).count + 1)

theorem payload_entry {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (request : s.regs.get .rbp = c.request.base)
    (i : Fin c.args.entries.size) (idx : s.regs.get .r15 = BitVec.ofNat 64 i.val) (proof : Bool)
    (dest : s.regs.get .rdi = c.cpu.regs.get .rdx + BitVec.ofNat 64 (recordOffset c.args i.val +
      if proof then 2064 else 0))
    (pc : s.rip = base + (if proof then 238#64 else 216#64)) (live : s.ms = none) (df : s.flags.df = false) :
    let t := payloadStart proof s
    t.rip = base + BitVec.ofNat 64 (recordPayload proof).offset ∧
      t.regs.get .rsi = (payloadRegion c.request proof).base + BitVec.ofNat 64 (payloadStride proof * i.val) ∧
      t.regs.get .rdi = c.cpu.regs.get .rdx + BitVec.ofNat 64 (payloadOffset c.args i.val proof) ∧
      t.regs.get .rcx = BitVec.ofNat 64 (recordPayload proof).count ∧ t.mem = s.mem ∧
      t.ms = none ∧ t.flags.df = false := by
  have source : tableAddress s (BitVec.ofNat 64 (payloadSlot proof)) = (payloadRegion c.request proof).base := by
    rw [tableAddress, request]
    cases proof
    · exact view.requestWord 5
    · exact view.requestWord 6
  cases proof
  · have h := payload_arguments s live
    refine ⟨?_, ?_, ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans df⟩
    · change (run preparePayload s).rip = _
      rw [h.1, pc, BitVec.add_assoc]
      rfl
    · change (run preparePayload s).regs.get .rsi = _
      rw [h.2.1, idx, show tableAddress s 40#64 = _ from source, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
      change BitVec.ofNat 64 i.val * 2048#64 + c.request.cells = c.request.cells + 2048#64 * BitVec.ofNat 64 i.val
      rw [BitVec.mul_comm, BitVec.add_comm]
    · change (run preparePayload s).regs.get .rdi = _
      rw [h.2.2.1, dest]
      simp [payloadOffset, BitVec.ofNat_add, BitVec.add_assoc]
  · have h := proof_arguments s live
    refine ⟨?_, ?_, h.2.2.1.trans dest, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans df⟩
    · change (run prepareProof s).rip = _
      rw [h.1, pc, BitVec.add_assoc]
      rfl
    · change (run prepareProof s).regs.get .rsi = _
      rw [h.2.1, idx, show tableAddress s 48#64 = _ from source, BitVec.ofNat_mul]
      change BitVec.ofNat 64 i.val * 48#64 + c.request.proofs = c.request.proofs + 48#64 * BitVec.ofNat 64 i.val
      rw [BitVec.mul_comm, BitVec.add_comm]

structure PayloadWrite {image : Image} {base : Val} (c : Invocation image base) (s : Cpu)
    (i : Fin c.args.entries.size) (proof : Bool) : Prop where
  result : CopyResult (recordPayload proof) s (payloadCopied proof s)
  view : View c (payloadCopied proof s).mem
  bytes : ByteSpan (byteView (payloadCopied proof s).mem)
    (c.cpu.regs.get .rdx + BitVec.ofNat 64 (payloadOffset c.args i.val proof)) (payloadBytes i proof)
  outside : ∀ p, ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) (payloadOffset c.args i.val proof)
    (payloadStride proof)).Contains p → (payloadCopied proof s).mem.read p = s.mem.read p

theorem payload_copy {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (i : Fin c.args.entries.size) (proof : Bool)
    (source : s.regs.get .rsi = (payloadRegion c.request proof).base + BitVec.ofNat 64 (payloadStride proof * i.val))
    (dest : s.regs.get .rdi = c.cpu.regs.get .rdx + BitVec.ofNat 64 (payloadOffset c.args i.val proof))
    (pc : s.rip = base + BitVec.ofNat 64 (recordPayload proof).offset)
    (count : s.regs.get .rcx = BitVec.ofNat 64 (recordPayload proof).count)
    (alive : s.ms = none) (df : s.flags.df = false) (code : loaded (chunks image) base s) :
    LinkedReplay (family image base) c.authority s
      (copyEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) (recordPayload proof).count) (payloadCopied proof s) ∧
    PayloadWrite c s i proof := by
  let src := payloadRegion c.request proof
  let work := c.args.work (c.cpu.regs.get .rdx)
  let a := payloadStride proof * i.val
  let b := payloadOffset c.args i.val proof
  have member := payload_member c proof
  have workMem : work ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [work, exclusive]
  have srcRoom : a + (recordPayload proof).count ≤ src.bytes := by
    have inside := i.isLt
    cases proof
    · change 2048 * i.val + 2048 ≤ 2048 * c.args.entries.size; omega
    · change 48 * i.val + 48 ≤ 48 * c.args.entries.size; omega
  have dstRoom : b + (recordPayload proof).count ≤ work.bytes := by
    have inside := i.isLt
    cases proof
    · change 72 + 48 * c.args.commitments.size + 2112 * i.val + 16 + 2048 ≤ workExtent _ _
      unfold workExtent inputExtent; omega
    · change 72 + 48 * c.args.commitments.size + 2112 * i.val + 2064 + 48 ≤ workExtent _ _
      unfold workExtent inputExtent; omega
  obtain ⟨run, copy⟩ := copy_borrowed c s (recordPayload proof) pc code alive df count
    member workMem a b srcRoom dstRoom source dest
  have width : (payloadBytes i proof).size = (recordPayload proof).count := (payload_size i proof).trans (by cases proof <;> rfl)
  obtain ⟨updated, body, outside⟩ := copy_written view copy member workMem a b srcRoom dstRoom
    source dest (payloadBytes i proof) width (payload_span i proof)
  refine ⟨run, copy, updated, body, ?_⟩
  cases proof <;> exact outside

end Crypto.Kzg.CellChallenge.X86_64
