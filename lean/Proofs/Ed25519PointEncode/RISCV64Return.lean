import Proofs.Ed25519PointEncode.RISCV64FinishReplay
import Proofs.Poly1305.RISCV64AeadGatePath

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedPhase borrowedSegmentFromPermissions
  segmentFromLoadedText forwardEven)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)

def returned (s : CPU) : CPU := execute encodeReturnCode s

structure ReturnTail {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 126#64
  text : CallerText encodeInstructions base 158 s
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 208#64
  status : s.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, s.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
    c.cpu.reg (frameSlot i.val).register

structure ReturnBoundary (initial input out : CPU) : Prop where
  pc : out.pc = initial.reg 1#5
  stack : out.reg 2#5 = initial.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = initial.reg (frameSlot i.val).register
  memory : out.mem = input.mem

theorem ReturnTail.effect {base : Addr} {c : Invocation base} {s : CPU} (tail : ReturnTail c s) :
    ReturnBoundary c.cpu s (returned s) := by
  have slots : s.reg 2#5 + 96#64 = savedBase c.cpu := by
    rw [tail.stack, savedBase]
    bv_omega
  have link : s.mem.read64 (savedBase c.cpu) = c.cpu.reg 1#5 := by simpa using tail.saved ⟨0, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, caller_return_memory 96 s⟩
  · change (execute (callerLeave 96) s).pc = _
    rw [caller_return_pc, slots, link]
    exact align_link _ c.returnEven
  · change (execute (callerLeave 96) s).reg 2#5 = _
    rw [caller_return_stack, tail.stack, BitVec.sub_add_cancel]
  · exact (execute_keeps_register (callerLeave 96) s 10#5 (by decide +kernel)).trans tail.status
  · intro i
    have list : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have present : frameSlot i.val ∈ frameSlots := by
      rw [list]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    change (execute (callerLeave 96) s).reg (frameSlot i.val).register = _
    rw [caller_return_slot 96 s _ present, frameSlotAddress, savedOffset, frameSlot_index i,
      BitVec.ofNat_add, ← BitVec.add_assoc, slots]
    exact tail.saved i

private theorem returnDecode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < encodeReturnImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk encodeReturnImage m n := by
  have endAt : 48 + encodeReturnImage.length ≤ instructions.length := by decide +kernel
  have inWhole : 48 + n < instructions.length := by omega
  have member : 48 + n ∈ checkedEd25519PointEncodeStarts := by
    rw [← Option.some.inj ed25519pointencodeDecodeStartsComplete]
    exact List.mem_range.mpr inWhole
  have agrees := ed25519pointencodeDecodeAtStarts m profile (48 + n) member
  have chunk : encodeReturnImage[n]! = instructions[48 + n]! := by
    rw [getElem!_pos encodeReturnImage n bound, getElem!_pos instructions _ inWhole]
    exact List.getElem_drop
  unfold ChunkImageDecodeAt at agrees ⊢
  simpa only [chunk] using agrees

private theorem loadSlots (slots : List FrameSlot) (s : CPU) (locals : Nat)
    (supported : slots.all (fun slot => decide (slot.register ≠ 2#5)) = true) :
    dataEvents (slots.map (fun slot => Crypto.Poly1305.RISCV64.scalar
      (.load .double slot.register 2#5 (savedOffset locals slot)) 2)) s =
      slots.map (fun slot => Access.read (frameSlotAddress locals s slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at supported
    let instruction := Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2#5 (savedOffset locals slot)) 2
    change Access.read (frameSlotAddress locals s slot) .double :: dataEvents _ (instruction.step s) = _
    have stack : (instruction.step s).reg 2#5 = s.reg 2#5 := by
      apply instruction.keeps_register
      change some slot.register ≠ some (2#5 : Crypto.RISCV64.Reg)
      exact fun eq => supported.1 (Option.some.inj eq)
    rw [ih _ supported.2]
    simp only [List.map_cons, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro slot _
    rw [frameSlotAddress, stack]
    rfl

private theorem callerLeaveData (n : Nat) (s : CPU) :
    dataEvents (callerLeave n) s = frameSlots.map (fun slot =>
      Access.read (s.reg 2#5 + savedOffset n slot) .double) := by
  unfold callerLeave
  rw [dataEvents_append]
  have noData (u : CPU) : dataEvents
      [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (n + 112))) 2,
        Crypto.Poly1305.RISCV64.scalar .ret 2] u = [] := rfl
  rw [noData, List.append_nil, loadSlots _ _ _ (by decide +kernel)]
  rfl

private theorem return_placement {base : Addr} {c : Invocation base} {s : CPU}
    (tail : ReturnTail c s) (stack : Crypto.Ed25519.FePow.RISCV64.ByteArea s (s.reg 2#5) 208) :
    SegmentAccess encodeReturnImage encodeReturnCode s (returned s) := by
  have split : encodeInstructions.take 48 ++ encodeReturnImage = encodeInstructions := List.take_append_drop _ _
  have grant (a : Access) (found : a ∈ dataEvents encodeReturnCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    change a ∈ dataEvents (callerLeave 96) s at found
    rw [callerLeaveData] at found
    obtain ⟨slot, here, rfl⟩ := List.mem_map.mp found
    have index := of_decide_eq_true (List.all_eq_true.mp
      (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot here)
    let word := stack.slice (96 + 8 * slot.index) 8 (by omega) (by omega) (by decide)
    refine ⟨?_, word.ram⟩
    change (((s.reg 2#5 + savedOffset 96 slot).toNat % 8 == 0) &&
      s.mem.canRead (s.reg 2#5 + savedOffset 96 slot) 8) = true
    rw [savedOffset, word.aligned, word.readable]
    rfl
  exact segmentFromLoadedText base (encodeInstructions.take 48) encodeReturnImage [] encodeReturnCode
    tail.pc (tail.pc.symm ▸ forwardEven base 126 c.even (by decide))
    (by rw [List.append_nil, split]; exact tail.text.loaded)
    158 tail.text.ram tail.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

theorem ReturnTail.path {base : Addr} {c : Invocation base} {s : CPU}
    (tail : ReturnTail c s) (stack : Crypto.Ed25519.FePow.RISCV64.ByteArea s (s.reg 2#5) 208)
    (permissions : ScopedPermissions (borrow base c.cpu) s.mem) :
    BorrowedPhase (borrow base c.cpu).protected s (returned s) :=
  borrowedSegmentFromPermissions (return_placement tail stack) (by decide +kernel)
    (by decide +kernel) returnDecode permissions

theorem FinishTail.outside {base : Addr} {c : Invocation base} {s : CPU} (h : FinishTail c s)
    (sep : CopySeparation s) (valid : (outputRegion c.cpu).Valid)
    (p : Addr) (apart : ¬ (outputRegion c.cpu).Contains p) :
    (encodedPointStored s).mem.cells p = s.mem.cells p := by
  let target := outputRegion c.cpu
  let hi := slice target 24 8
  have fit : 24 + 8 ≤ target.bytes := by change 32 ≤ 32; exact Nat.le_refl _
  have high : 8 ≤ (p - hi.base).toNat :=
    caller_outside_delta hi (slice_valid valid fit (by decide)) p (fun hit =>
      apart (slice_inside valid fit (by decide) p hit))
  rw [finishMemory s sep, h.destination, show (outputRegion c.cpu).base + 24#64 = hi.base from rfl,
    write64_cells_outside _ _ _ _ high]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ valid p apart)

set_option maxRecDepth 12000 in
theorem FinishTail.returnTail {base : Addr} {c : Invocation base} {s : CPU} (h : FinishTail c s)
    (text : CallerText encodeInstructions base 158 s)
    (stackValid : (stackRegion c.cpu).Valid) (outputValid : (outputRegion c.cpu).Valid)
    (allowed : ∀ a ∈ finishEvents s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (saved : ∀ i : Fin 13, s.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register) :
    ReturnTail c (encodedPointStored s) := by
  have sep := h.separation stackValid outputValid
  obtain ⟨_, stack, status⟩ := finishRegisters s sep
  refine ⟨(finishPC s).trans (by rw [h.pc, BitVec.add_assoc]; rfl),
    text.segment (finish_placement text c.even h.pc allowed) (by decide +kernel) rfl,
    stack.trans h.stack, status.trans h.status, ?_⟩
  intro i
  rw [← saved i]
  apply read64_eq_of_cells
  intro j
  apply h.outside sep outputValid
  intro out
  have addr : savedBase c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      (stackRegion c.cpu).base + BitVec.ofNat 64 (368 + 8 * i.val + j.val) := by
    unfold savedBase stackRegion
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  rw [addr] at out
  have here := caller_region_contains_offset _ stackValid (368 + 8 * i.val + j.val) (by
    change 368 + 8 * i.val + j.val < 480
    have := i.isLt
    have := j.isLt
    omega)
  exact c.stackOutput _ ⟨here, out⟩

open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode observePolyCode_length borrowedSegment_observed)

theorem ReturnTail.counted {base : Addr} {c : Invocation base} {s : CPU}
    (tail : ReturnTail c s) (stack : Crypto.Ed25519.FePow.RISCV64.ByteArea s (s.reg 2#5) 208)
    (permissions : ScopedPermissions (borrow base c.cpu) s.mem) :
    ∃ events, BorrowedSailTrace (borrow base c.cpu).protected s events (returned s) ∧ events.length = 15 ∧ events = (observePolyCode encodeReturnCode s) := by
  refine ⟨_, borrowedSegment_observed (return_placement tail stack)
    (by decide +kernel) (by decide +kernel) returnDecode permissions, ?_, rfl⟩
  rw [observePolyCode_length]
  rfl

end Crypto.Ed25519.PointEncode.RISCV64
