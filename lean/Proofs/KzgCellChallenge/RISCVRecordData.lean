import Proofs.KzgCellChallenge.RISCVRecordArguments
import Proofs.KzgCellChallenge.RISCVEndianReplay

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (DataGrants execute data_grants_of_events)
open Crypto.HMACSHA256 (regionSlice)

def recordOffset (args : Inputs) (i : Nat) := 72 + 48 * args.commitments.size + 2112 * i

def recordDest {image : Image} {base : Addr} (c : Invocation image base) (i : Nat) : Addr :=
  c.cpu.reg 12#5 + BitVec.ofNat 64 (recordOffset c.args i)

def arrayRegion {args : Inputs} (layout : args.Layout) (cell : Bool) : Region :=
  ⟨if cell then layout.cellIndices else layout.commitmentIndices, 8 * args.entries.size⟩

def payloadRegion {args : Inputs} (layout : args.Layout) (proof : Bool) : Region :=
  if proof then ⟨layout.proofs, 48 * args.entries.size⟩ else ⟨layout.cells, 2048 * args.entries.size⟩

theorem array_member {args : Inputs} (layout : args.Layout) (cell : Bool) : arrayRegion layout cell ∈ layout.shared := by
  cases cell <;> simp [arrayRegion, RequestLayout.shared]

theorem payload_member {args : Inputs} (layout : args.Layout) (proof : Bool) :
    payloadRegion layout proof ∈ layout.shared := by
  cases proof <;> simp [payloadRegion, RequestLayout.shared]

def recordIndex {args : Inputs} (i : Fin args.entries.size) (cell : Bool) : Nat :=
  if cell then args.entries[i].cellIndex.toNat else args.entries[i].commitmentIndex.toNat

theorem read_index_slot {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (request : s.reg 18#5 = c.request.base)
    (i : Fin c.args.entries.size) (index : s.reg 23#5 = BitVec.ofNat 64 i.val) (cell : Bool) :
    selectedAddress s (if cell then 32#64 else 24#64) =
      (arrayRegion c.request cell).base + BitVec.ofNat 64 (8 * i.val) := by
  have slot : requestAddress s (if cell then 32#64 else 24#64) = (arrayRegion c.request cell).base := by
    unfold requestAddress
    rw [request]
    cases cell
    · exact view.requestWord 3
    · exact view.requestWord 4
  rw [selectedAddress, slot, index, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  bv_omega

theorem index_ready {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (request : s.reg 18#5 = c.request.base)
    (i : Fin c.args.entries.size) (index : s.reg 23#5 = BitVec.ofNat 64 i.val) (cell : Bool)
    (scaled : cell = true → s.reg 7#5 = s.reg 23#5 <<< 3) :
    DataGrants (indexArgs cell) s ∧ (execute (indexArgs cell) s).reg 14#5 =
      BitVec.ofNat 64 (recordIndex i cell) := by
  let r := arrayRegion c.request cell
  have rm := array_member c.request cell
  have room : 8 * i.val + 8 ≤ r.bytes := by change _ ≤ 8 * _; have := i.isLt; omega
  have listed : r ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := List.mem_append_left _ rm
  have requestListed : c.request.request ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by
    simp [shared, RequestLayout.shared]
  have requestAlign := c.geometry.aligned c.request.request (List.mem_append_left _
    (by simp [RequestLayout.shared]))
  have rAlign := c.geometry.aligned r (List.mem_append_left _ rm)
  have selected := read_index_slot view request i index cell
  refine ⟨?_, ?_⟩
  · apply data_grants_of_events
    rw [(record_arg_events s cell scaled).1, selected, request]
    intro a hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      cases cell
      · exact ⟨aligned_address _ 24 requestAlign (by decide), view.read requestListed 24 8 (by change 24 + 8 ≤ 56; decide)⟩
      · exact ⟨aligned_address _ 32 requestAlign (by decide), view.read requestListed 32 8 (by change 32 + 8 ≤ 56; decide)⟩
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨aligned_address _ _ rAlign (by omega), view.read listed _ 8 room⟩
  · rw [(index_arguments s cell scaled).2.1, selected, view.word listed _ room]
    cases cell
    · exact c.encoded.commitmentIndex i
    · exact c.encoded.cellIndex i

def payloadStride (proof : Bool) : Nat := if proof then 48 else 2048

def payloadBytes {args : Inputs} (i : Fin args.entries.size) (proof : Bool) : ByteArray :=
  if proof then ⟨args.entries[i].proof.toArray⟩ else ⟨(encodeCell args.entries[i].evaluations).toArray⟩

theorem payload_size {args : Inputs} (i : Fin args.entries.size) (proof : Bool) :
    (payloadBytes i proof).size = payloadStride proof := by
  cases proof <;> simp [payloadBytes, payloadStride, ByteArray.size]
  decide +kernel

theorem payload_span {image : Image} {base : Addr} {c : Invocation image base}
    (i : Fin c.args.entries.size) (proof : Bool) :
    ByteSpan c.cpu.mem ((payloadRegion c.request proof).base + BitVec.ofNat 64 (payloadStride proof * i.val))
      (payloadBytes i proof) := by
  intro j
  rw [getElem!_pos (payloadBytes i proof) j.val j.isLt, BitVec.add_assoc, ← BitVec.ofNat_add]
  have fits : j.val < payloadStride proof := payload_size i proof ▸ j.isLt
  cases proof
  · exact c.encoded.cell i ⟨j.val, fits⟩
  · exact c.encoded.proof i ⟨j.val, fits⟩

theorem payload_ready {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (request : s.reg 18#5 = c.request.base)
    (i : Fin c.args.entries.size) (index : s.reg 23#5 = BitVec.ofNat 64 i.val) (proof : Bool)
    (cursor : s.reg 22#5 = c.cpu.reg 12#5 + BitVec.ofNat 64 (recordOffset c.args i.val +
      (if proof then 2064 else 0))) :
    let ops := if proof then proofArgs else cellArgs
    let next := execute ops s
    DataGrants ops s ∧ next.reg 14#5 =
        (payloadRegion c.request proof).base + BitVec.ofNat 64 (payloadStride proof * i.val) ∧
      next.reg 22#5 = c.cpu.reg 12#5 + BitVec.ofNat 64 (recordOffset c.args i.val +
        (if proof then 2064 else 16)) ∧
      next.reg 15#5 = BitVec.ofNat 64 (payloadStride proof) ∧ next.mem = s.mem := by
  have requestListed : c.request.request ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by
    simp [shared, RequestLayout.shared]
  have requestAlign := c.geometry.aligned c.request.request (List.mem_append_left _
    (by simp [RequestLayout.shared]))
  have rights (off : Nat) (align : off % 8 = 0) (room : off + 8 ≤ 56) :
      (Access.read (s.reg 18#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [request]
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨aligned_address _ _ requestAlign align, view.read requestListed off 8 room⟩
  have addr (proof : Bool) : requestAddress s (if proof then 48#64 else 40#64) =
      (payloadRegion c.request proof).base := by
    unfold requestAddress
    rw [request]
    cases proof
    · exact view.requestWord 5
    · exact view.requestWord 6
  have events := (record_arg_events s false (fun impossible => Bool.noConfusion impossible)).2
  cases proof
  · have effect := cell_arguments s
    have src := addr false
    refine ⟨?_, ?_, ?_, effect.2.2.1, effect.2.2.2.2⟩
    · apply data_grants_of_events
      change ∀ a ∈ Crypto.Poly1305.RISCV64.dataEvents cellArgs s, a.permitted s.mem = true
      rw [events.1]
      intro access hit
      rw [List.mem_singleton.mp hit]
      exact rights 40 (by decide) (by decide)
    · change (execute cellArgs s).reg 14#5 =
        (payloadRegion c.request false).base + BitVec.ofNat 64 (2048 * i.val)
      rw [effect.2.1, show requestAddress s 40#64 = _ from src, index,
        BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
      bv_omega
    · change (execute cellArgs s).reg 22#5 = _
      rw [effect.2.2.2.1, cursor]
      simp only [Bool.false_eq_true, if_false, Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]
  · have effect := proof_arguments s
    have src := addr true
    refine ⟨?_, ?_, effect.2.2.2.1.trans cursor, effect.2.2.1, effect.2.2.2.2⟩
    · apply data_grants_of_events
      change ∀ a ∈ Crypto.Poly1305.RISCV64.dataEvents proofArgs s, a.permitted s.mem = true
      rw [events.2]
      intro access hit
      rw [List.mem_singleton.mp hit]
      exact rights 48 (by decide) (by decide)
    · change (execute proofArgs s).reg 14#5 =
        (payloadRegion c.request true).base + BitVec.ofNat 64 (48 * i.val)
      rw [effect.2.1, show requestAddress s 48#64 = _ from src, index, BitVec.ofNat_mul]
      bv_omega

end Crypto.Kzg.CellChallenge.RISCV64
