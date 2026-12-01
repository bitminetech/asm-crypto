import Proofs.Poly1305.RISCV64AeadTagPath
import Proofs.Poly1305.RISCV64AeadReturn
import Proofs.Poly1305.ARM64AeadOutput

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline Crypto.Reference
open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell
  address_delta bv_add_sub_add_left)
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ChaCha20 (atByte readBytes)
open Crypto.Poly1305.ARM64 (aeadResultExtent header_frame encoded_output_header output_layout)
open EthLib.Base (packBytes)

def aeadReference {base mode} (call : AeadInvocation base mode) : ChaCha20AeadResult :=
  mode.reference call.key call.nonce call.text call.aad call.capacity

def outHeader (mode : AeadMode) : List Op :=
  match mode with
  | .seal => sealHeader
  | .openPacket => openHeader

def outHeaderOffset : AeadMode → Nat
  | .seal => 0xc4
  | .openPacket => 0xde

def outputBytes {base mode} (call : AeadInvocation base mode) : Nat :=
  cipherCount call + (if mode = .seal then 16 else 0)

theorem aead_output_capacity {base mode} (call : AeadInvocation base mode)
    (fits : mode.required call.text.bytes ≤ call.capacity) :
    24 + outputBytes call ≤ call.capacity := by
  cases mode
  · change 24 + (call.text.bytes.size + 16) ≤ call.capacity
    change 40 + call.text.bytes.size ≤ call.capacity at fits
    omega
  · simpa [outputBytes] using fits

theorem return_saved_word {base mode} (call : AeadInvocation base mode) (m : Arm64.Memory)
    (frame : ∀ p, 432 ≤ (p - (aeadStack call.cpu).base).toNat →
      (aeadStack call.cpu).Contains p → m.cells p = (savedFrame call.cpu).cells p)
    (i : Fin 13) : m.read64 (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.reg (frameSlot i.val).register := by
  have packed : (savedFrame call.cpu).read64 (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.reg (frameSlot i.val).register :=
    writeWords_word _ _ _ 13 i.val i.isLt (by decide)
  refine (read64_eq_of_cells _ ?_).trans packed
  intro j
  rw [aead_saved, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have small : 432 + (8 * i.val + j.val) < 544 := by have := i.isLt; have := j.isLt; omega
  apply frame
  · rw [address_delta, BitVec.toNat_ofNat]
    omega
  · exact caller_region_contains_offset _ call.stackExtent _ small

theorem saved_frame_exterior {base mode} (call : AeadInvocation base mode) (p : Word)
    (outside : 544 ≤ (p - (aeadStack call.cpu).base).toNat) :
    (savedFrame call.cpu).cells p = call.cpu.mem.cells p := by
  unfold savedFrame
  apply writeWords_outside
  rw [aead_saved, copy_offset_distance _ _ 432 (by omega)]
  omega

theorem output_cap_off_stack {base mode} (call : AeadInvocation base mode) {i : Nat}
    (hi : i < call.capacity) : 544 ≤
      ((aeadOutput call.cpu call.capacity).base + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat := by
  apply caller_outside_delta _ call.stackExtent
  intro h
  exact call.stackOutput _ ⟨h, caller_region_contains_offset _ call.outputExtent i hi⟩

theorem initial_capacity_word {base mode} (call : AeadInvocation base mode) {m : Arm64.Memory}
    (keep : ∀ i < 8, m.cells ((aeadOutput call.cpu call.capacity).base + BitVec.ofNat 64 i) =
      (savedFrame call.cpu).cells ((aeadOutput call.cpu call.capacity).base + BitVec.ofNat 64 i)) :
    m.read64 (aeadOutput call.cpu call.capacity).base = BitVec.ofNat 64 call.capacity := by
  refine (read64_eq_of_cells _ ?_).trans call.capacityEncoding
  intro i
  have hi := i.isLt
  exact (keep i.val hi).trans (saved_frame_exterior call _ (output_cap_off_stack call (by have := call.capacityHeader; omega)))

private theorem header_accesses (mode : AeadMode) (s : CPU) :
    dataEvents (outHeader mode) s =
      [.write (s.reg 21#5 + 8#64) .double, .write (s.reg 21#5 + 16#64) .double] := by
  cases mode <;> simp (config := {decide := true}) [outHeader, sealHeader, openHeader, loadImmediate,
    scalar, dataEvents, Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step]

private theorem header_checked (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (outHeaderOffset mode) (outHeader mode) = true := by
  cases mode <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem aead_write_header {base mode s first} (call : AeadInvocation base mode)
    (run : AeadReplay mode base call.cpu first s) (args : GateArguments call s)
    (pc : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (outHeaderOffset mode))
    (count : s.reg 22#5 = BitVec.ofNat 64 (cipherCount call))
    (room : mode.required call.text.bytes ≤ call.capacity) :
    ∃ out events, AeadReplay mode base call.cpu (first ++ events) out ∧
      out.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (aeadExitOffset mode) ∧
      out.reg 2#5 = aeadWorkspace call.cpu ∧ out.reg 10#5 = 0#64 ∧
      out.mem = Crypto.Poly1305.ARM64.aeadOutputHeader s.mem (aeadOutput call.cpu call.capacity).base
        (BitVec.ofNat 64 (outputBytes call)) ∧
      FragmentTrace (outHeader mode) (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (outHeaderOffset mode))
        [(21#5, (aeadOutput call.cpu call.capacity).base)] events := by
  have capacity : 24 ≤ call.capacity := by have := aead_output_capacity call room; omega
  have grants : DataGrants (outHeader mode) s := by
    apply data_grants_of_events
    rw [header_accesses]
    intro a present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      rw [args.output]
      exact ⟨aligned_add _ _ call.outputAlign (by decide), aead_output_write call run 8 8 (by omega)⟩
    · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      rw [args.output]
      exact ⟨aligned_add _ _ call.outputAlign (by decide), aead_output_write call run 16 8 (by omega)⟩
  obtain ⟨trace, path, body⟩ := run.fragment call (header_checked mode) pc grants
  refine ⟨execute (outHeader mode) s, trace, path, ?_, ?_, ?_, ?_, ?_⟩
  · cases mode
    · change (execute sealHeader s).pc = _
      rw [(seal_header_effect s).1, pc, BitVec.add_assoc]
      rfl
    · change (execute openHeader s).pc = _
      rw [(open_header_effect s).1, pc, BitVec.add_assoc]
      rfl
  · have safe : (outHeader mode).all (fun i => !(i.target == some 2#5)) = true := by cases mode <;> decide
    exact (execute_keeps_register _ _ _ safe).trans args.stack
  · cases mode
    · exact (seal_header_effect s).2.1
    · exact (open_header_effect s).2.1
  · cases mode
    · change (execute sealHeader s).mem = _
      rw [(seal_header_effect s).2.2, args.output, count]
      change _ = Crypto.Poly1305.ARM64.aeadOutputHeader s.mem (aeadOutput call.cpu call.capacity).base
        (BitVec.ofNat 64 (cipherCount call + 16))
      rw [BitVec.ofNat_add]
      rfl
    · change (execute openHeader s).mem = _
      rw [(open_header_effect s).2.2, args.output, count]
      simp only [outputBytes, if_neg (by decide : AeadMode.openPacket ≠ .seal), Nat.add_zero]
      rfl
  · apply FragmentTrace.of_replay body pc
    intro pair member
    obtain rfl := List.mem_singleton.mp member
    exact args.output

structure AeadExitReady {base mode} (call : AeadInvocation base mode) (out : CPU) : Prop where
  ready : AeadReturnReady call out
  status : (aeadReference call).status = some (out.reg 10#5).toNat
  output : ∀ value, (aeadReference call).output = some value →
    value.WellFormed ∧ EncodedByteList out.mem (aeadOutput call.cpu call.capacity).base value
  frame : ∀ p, 544 ≤ (p - (aeadStack call.cpu).base).toNat →
    aeadResultExtent (aeadReference call) ≤ (p - (aeadOutput call.cpu call.capacity).base).toNat →
    out.mem.cells p = call.cpu.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem aead_finish_output {base mode s first} (call : AeadInvocation base mode)
    (run : AeadReplay mode base call.cpu first s) (args : GateArguments call s)
    (pc : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (outHeaderOffset mode))
    (count : s.reg 22#5 = BitVec.ofNat 64 (cipherCount call))
    (room : mode.required call.text.bytes ≤ call.capacity)
    (bytes : ByteArray) (size : bytes.size = outputBytes call)
    (payload : messageAt s.mem (targetAddr call) bytes.size = bytes)
    (reference : aeadReference call = .ok ⟨call.capacity, 24, bytes⟩)
    (cap : s.mem.read64 (aeadOutput call.cpu call.capacity).base = BitVec.ofNat 64 call.capacity)
    (before : ∀ p, 432 ≤ (p - (aeadStack call.cpu).base).toNat →
      (outputBytes call ≤ (p - targetAddr call).toNat) → s.mem.cells p = (savedFrame call.cpu).cells p) :
    ∃ out events, AeadReplay mode base call.cpu (first ++ events) out ∧ AeadExitReady call out ∧
      FragmentTrace (outHeader mode) (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (outHeaderOffset mode))
        [(21#5, (aeadOutput call.cpu call.capacity).base)] events := by
  obtain ⟨out, events, done, atExit, stack, status, memory, headerTrace⟩ := aead_write_header call run args pc count room
  have fit : 24 + bytes.size ≤ call.capacity := size ▸ aead_output_capacity call room
  have unchanged (p : Word) (away : 24 + bytes.size ≤ (p - (aeadOutput call.cpu call.capacity).base).toNat) :
      out.mem.cells p = s.mem.cells p := by
    rw [memory]
    apply header_frame
    rw [copy_offset_distance _ _ 8 (by omega)]
    omega
  have saved : ∀ i : Fin 13, out.mem.read64 (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.reg (frameSlot i.val).register := by
    apply return_saved_word call
    intro p outside inStack
    have disjoint : ¬(aeadOutput call.cpu call.capacity).Contains p := fun h => call.stackOutput _ ⟨inStack, h⟩
    have far := caller_outside_delta _ call.outputExtent p disjoint
    change call.capacity ≤ _ at far
    have tail : outputBytes call ≤ (p - targetAddr call).toNat := by
      rw [targetAddr, copy_offset_distance _ _ 24 (by omega)]
      omega
    exact (unchanged p (by omega)).trans (before p outside tail)
  have encoded : EncodedByteList out.mem (aeadOutput call.cpu call.capacity).base ⟨call.capacity, 24, bytes⟩ := by
    rw [memory, ← size]
    exact encoded_output_header _ _ _ _ cap (fit.trans_lt call.capacityFits) payload
  refine ⟨out, events, done, ⟨⟨atExit, stack, saved⟩, ?_, ?_, ?_⟩, headerTrace⟩
  · rw [reference, status]
    rfl
  · intro value good
    rw [reference] at good
    change some _ = some value at good
    obtain rfl := Option.some.inj good
    exact ⟨output_layout _ _ fit, encoded⟩
  · intro p outside after
    rw [reference] at after
    change 24 + bytes.size ≤ _ at after
    have tail : outputBytes call ≤ (p - targetAddr call).toNat := by
      rw [← size, targetAddr, copy_offset_distance _ _ 24 (by omega)]
      omega
    exact (unchanged p after).trans ((before p (by omega) tail).trans (saved_frame_exterior call p outside))

end Crypto.Poly1305.RISCV64
