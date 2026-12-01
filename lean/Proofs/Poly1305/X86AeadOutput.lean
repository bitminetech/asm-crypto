import Proofs.Poly1305.X86AeadTagPath
import Proofs.Poly1305.X86AeadReturn
import Proofs.Poly1305.ARM64AeadOutput

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline Crypto.Reference
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta bv_add_sub_add_left)
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory store64_outside frame_saved_word
  frame_saved_outside frame_saved_memory)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.ARM64 (aeadResultExtent aeadOutputHeader header_frame encoded_output_header output_layout)

def aeadReference {base mode} (call : AeadInvocation base mode) : ChaCha20AeadResult :=
  mode.reference call.key call.nonce call.text call.aad call.capacity

theorem return_saved_word {base mode} (call : AeadInvocation base mode) (m : Mem)
    (frame : ∀ p, 304 ≤ (p - (aeadStack call.cpu).base).toNat →
      (aeadStack call.cpu).Contains p → m.read p = (pushedMemory call.cpu 6).read p)
    (i : Fin 6) : m.readSize .q (savedBase call.cpu + BitVec.ofNat 64 (savedOffset i)) =
      call.cpu.regs.get (savedReg i) := by
  have known := frame_saved_word .entry call.cpu i
  rw [frame_saved_memory] at known
  refine (Mem.readN_congr _ _ _ 8 ?_).trans known
  intro j hi
  rw [aead_saved, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have small : 304 + (savedOffset i + j) < 352 := by
    have bound := i.isLt
    unfold savedOffset
    omega
  apply frame
  · rw [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat]
    omega
  · exact caller_region_contains_offset _ call.stackExtent _ small

theorem saved_frame_exterior {base mode} (call : AeadInvocation base mode) (p : Word)
    (outside : 352 ≤ (p - (aeadStack call.cpu).base).toNat) :
    (pushedMemory call.cpu 6).read p = call.cpu.mem.read p := by
  have checked : 48 ≤ (p - savedBase call.cpu).toNat := by
    rw [aead_saved, copy_offset_distance _ _ 304 (by omega)]
    omega
  simpa only [frame_saved_memory] using frame_saved_outside .entry call.cpu p checked

theorem output_cap_off_stack {base mode} (call : AeadInvocation base mode) {i : Nat}
    (hi : i < call.capacity) : 352 ≤
      ((aeadOutput call.cpu call.capacity).base + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat := by
  apply caller_outside_delta _ call.stackExtent
  intro h
  exact call.stackOutput _ ⟨h, caller_region_contains_offset _ call.outputExtent i hi⟩

theorem initial_capacity_word {base mode} (call : AeadInvocation base mode) {m : Mem}
    (keep : ∀ i < 8, m.read ((aeadOutput call.cpu call.capacity).base + BitVec.ofNat 64 i) =
      (pushedMemory call.cpu 6).read ((aeadOutput call.cpu call.capacity).base + BitVec.ofNat 64 i)) :
    (byteView m).read64 (aeadOutput call.cpu call.capacity).base = BitVec.ofNat 64 call.capacity := by
  rw [← byteView_read64]
  refine (Mem.readN_congr _ _ _ 8 ?_).trans call.capacityEncoding
  intro i hi
  exact (keep i hi).trans (saved_frame_exterior call _ (output_cap_off_stack call (by have := call.capacityHeader; omega)))

structure AeadExitReady {base mode} (call : AeadInvocation base mode) (out : Cpu) : Prop where
  ready : AeadReturnReady call out
  status : (aeadReference call).status = some (out.regs.get .rax).toNat
  output : ∀ value, (aeadReference call).output = some value →
    value.WellFormed ∧ EncodedByteList (byteView out.mem) (aeadOutput call.cpu call.capacity).base value
  frame : ∀ p, 352 ≤ (p - (aeadStack call.cpu).base).toNat →
    aeadResultExtent (aeadReference call) ≤ (p - (aeadOutput call.cpu call.capacity).base).toNat →
    out.mem.read p = call.cpu.mem.read p

theorem aead_exit_without_output {base mode s} (call : AeadInvocation base mode)
    (pc : s.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (aeadExitOffset mode))
    (live : s.ms = none) (stack : s.regs.get .rsp = aeadWorkspace call.cpu)
    (memory : ∀ p, 304 ≤ (p - (aeadStack call.cpu).base).toNat → s.mem.read p = (pushedMemory call.cpu 6).read p)
    (status : (aeadReference call).status = some (s.regs.get .rax).toNat)
    (none : (aeadReference call).output = Option.none) : AeadExitReady call s := by
  refine ⟨⟨pc, live, stack, return_saved_word call s.mem (fun p h _ => memory p h)⟩, status, ?_, ?_⟩
  · intro output eq
    rw [none] at eq
    contradiction
  · intro p outside _
    exact (memory p (by omega)).trans (saved_frame_exterior call p outside)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem aead_output_ready {base mode out} (call : AeadInvocation base mode) (payloadMem : Mem)
    (pc : out.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (aeadExitOffset mode))
    (live : out.ms = none) (stack : out.regs.get .rsp = aeadWorkspace call.cpu) (status : out.regs.get .rax = 0#64)
    (bytes : ByteArray) (fits : 24 + bytes.size ≤ call.capacity)
    (payload : messageAt (byteView payloadMem) (targetAddr call) bytes.size = bytes)
    (reference : aeadReference call = .ok ⟨call.capacity, 24, bytes⟩)
    (cap : (byteView payloadMem).read64 (aeadOutput call.cpu call.capacity).base = BitVec.ofNat 64 call.capacity)
    (actual : byteView out.mem = aeadOutputHeader (byteView payloadMem) (aeadOutput call.cpu call.capacity).base
      (BitVec.ofNat 64 bytes.size))
    (before : ∀ p, 304 ≤ (p - (aeadStack call.cpu).base).toNat →
      bytes.size ≤ (p - targetAddr call).toNat → payloadMem.read p = (pushedMemory call.cpu 6).read p) :
    AeadExitReady call out := by
  have unchanged (p : Word) (away : 24 + bytes.size ≤ (p - (aeadOutput call.cpu call.capacity).base).toNat) :
      out.mem.read p = payloadMem.read p := by
    change (byteView out.mem).read8 p = (byteView payloadMem).read8 p
    rw [actual]
    apply Crypto.ARM64.Imported.read8_of_cell
    apply header_frame
    rw [copy_offset_distance _ _ 8 (by omega)]
    omega
  have saved : ∀ i : Fin 6, out.mem.readSize .q (savedBase call.cpu + BitVec.ofNat 64 (savedOffset i)) =
      call.cpu.regs.get (savedReg i) := by
    apply return_saved_word call
    intro p outside inStack
    have disjoint : ¬(aeadOutput call.cpu call.capacity).Contains p := fun h => call.stackOutput _ ⟨inStack, h⟩
    have far := caller_outside_delta _ call.outputExtent p disjoint
    change call.capacity ≤ _ at far
    have tail : bytes.size ≤ (p - targetAddr call).toNat := by
      rw [targetAddr, copy_offset_distance _ _ 24 (by omega)]
      omega
    exact (unchanged p (by omega)).trans (before p outside tail)
  have encoded : EncodedByteList (byteView out.mem) (aeadOutput call.cpu call.capacity).base ⟨call.capacity, 24, bytes⟩ := by
    rw [actual]
    exact encoded_output_header _ _ _ _ cap (fits.trans_lt call.capacityFits) payload
  refine ⟨⟨pc, live, stack, saved⟩, ?_, ?_, ?_⟩
  · rw [reference, status]
    rfl
  · intro value good
    rw [reference] at good
    change some _ = some value at good
    obtain rfl := Option.some.inj good
    exact ⟨output_layout _ _ fits, encoded⟩
  · intro p outside after
    rw [reference] at after
    change 24 + bytes.size ≤ _ at after
    have tail : bytes.size ≤ (p - targetAddr call).toNat := by
      rw [targetAddr, copy_offset_distance _ _ 24 (by omega)]
      omega
    exact (unchanged p after).trans ((before p (by omega) tail).trans (saved_frame_exterior call p outside))

end Crypto.Poly1305.X86_64
