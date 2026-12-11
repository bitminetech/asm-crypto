import Proofs.Ed25519FePow.RISCV64FreshEntry
import Proofs.Ed25519FePow.RISCV64FreshIteration
import Proofs.Poly1305.RISCV64MacFinish
import Proofs.RISCV64.Generated.SailEd25519FePowOutputDecode
import Proofs.RISCV64.Generated.SailEd25519FePowStatusDecode
import Proofs.RISCV64.Generated.SailEd25519FePowReturnDecode

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode powerOutputCode)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)

def outputStored (s : CPU) := execute powerOutputCode s
def outputReady (s : CPU) := execute [successStatus] (outputStored s)
def returned (s : CPU) := execute powerReturnCode (outputReady s)

theorem output_code : powerOutputCode = outputCopy.code 4 := by decide +kernel

private theorem output_addresses (s : CPU) :
    outputCopy.source s = s.reg 2#5 + 32#64 ∧ outputCopy.target s = s.reg 8#5 := by
  change _ = _ ∧ s.reg 8#5 + 0#64 = _
  exact ⟨rfl, BitVec.add_zero _⟩

theorem scratch_byte {base : Addr} {c : Invocation base} {s : CPU} (w : Working c s)
    (offset : Nat) (fit : 64 + offset < 272) :
    (stackRegion c.cpu).Contains (s.reg 2#5 + BitVec.ofNat 64 offset) := by
  rw [w.stack, localStack_from_bottom, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.stack.ram.noWrap _ fit

theorem output_effect {base : Addr} {c : Invocation base} {s : CPU} (w : Working c s) :
    CopyEffect outputCopy s (outputStored s) 4 := by
  rw [outputStored, output_code]
  apply copy_value _ _ (by decide) (by decide)
  intro i j
  rw [(output_addresses s).1, (output_addresses s).2, w.dest]
  apply caller_outside_delta (outputRegion c.cpu) c.outputRAM.noWrap
  intro hit
  apply c.stackOutput _ ⟨?_, hit⟩
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact scratch_byte w _ (by have := i.isLt; have := j.isLt; omega)

theorem output_reads {base : Addr} {c : Invocation base} {s : CPU} (w : Working c s) (i : Fin 4) :
    ExponentWordMemory s (outputCopy.source s + BitVec.ofNat 64 (8 * i.val)) := by
  have word := w.local_area.slice (32 + 8 * i.val) 8 (by have := i.isLt; omega) (by omega) (by decide)
  change ByteArea s (s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i.val)) 8 at word
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at word
  exact ⟨word.ram, word.aligned, word.readable⟩

theorem output_writes {base : Addr} {c : Invocation base} {s : CPU} (w : Working c s)
    (permissions : ∀ p, (outputRegion c.cpu).Contains p → s.mem.canWrite p 1 = true) (i : Fin 4) :
    let a := Access.write (outputCopy.target s + BitVec.ofNat 64 (8 * i.val)) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  dsimp only
  rw [(output_addresses s).2, w.dest]
  have fit : 8 * i.val + 8 ≤ 32 := by have := i.isLt; omega
  have noWrap := c.outputRAM.noWrap
  have small : 8 * i.val < 2 ^ 64 := by omega
  have address : (c.cpu.reg 12#5 + BitVec.ofNat 64 (8 * i.val)).toNat =
      (outputRegion c.cpu).base.toNat + 8 * i.val := by
    change (outputRegion c.cpu).base.toNat + 32 ≤ 2 ^ 64 at noWrap
    have bound : (outputRegion c.cpu).base.toNat + 8 * i.val < 2 ^ 64 := by omega
    change (c.cpu.reg 12#5).toNat + 8 * i.val < 2 ^ 64 at bound
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt bound]
    rfl
  refine ⟨?_, c.outputRAM.offset fit (by decide : 0 < 8)⟩
  change (((c.cpu.reg 12#5 + BitVec.ofNat 64 (8 * i.val)).toNat % 8 == 0) &&
    s.mem.canWrite (c.cpu.reg 12#5 + BitVec.ofNat 64 (8 * i.val)) 8) = true
  have wr := caller_region_write s.mem (outputRegion c.cpu) noWrap permissions _ _ fit
  change s.mem.canWrite (c.cpu.reg 12#5 + BitVec.ofNat 64 (8 * i.val)) 8 = true at wr
  rw [address, Nat.add_mod, c.outputAligned, Nat.mul_mod_right, wr]
  rfl

set_option maxRecDepth 8192 in
theorem output_trace {base : Addr} {c : Invocation base} {s : CPU}
    (w : Working c s) (pc : s.pc = base + 138#64)
    (permissions : ∀ p, (outputRegion c.cpu).Contains p → s.mem.canWrite p 1 = true) :
    BorrowedSailTrace (scope base c.cpu).protected s (observePolyCode powerOutputCode s) (outputStored s) := by
  have grants (a : Access) (used : a ∈ dataEvents powerOutputCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [output_code] at used
    exact copy_grants (by decide) (by decide) (output_reads w) (output_writes w permissions) a used
  apply trace_from_window 56 8 powerOutputCode w.wrapper c.even pc
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) grants
    (by decide +kernel) (by decide +kernel) ?_ w.scopeRights
  intro m j profile fit
  apply ed25519fepowoutputDecodeAtStarts m profile
  rw [← Option.some.inj ed25519fepowoutputDecodeStartsComplete]
  exact List.mem_range.mpr fit

set_option maxRecDepth 8192 in
theorem status_trace {base : Addr} {c : Invocation base} {s : CPU}
    (w : Working c s) (pc : s.pc = base + 162#64) :
    BorrowedSailTrace (scope base c.cpu).protected s (observePolyCode [successStatus] s)
      (execute [successStatus] s) := by
  apply trace_from_window 64 1 [successStatus] w.wrapper c.even pc (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) ?_ (by decide +kernel) (by decide +kernel) ?_ w.scopeRights
  · intro _ h
    exact (List.not_mem_nil h).elim
  · intro m j profile fit
    apply ed25519fepowstatusDecodeAtStarts m profile
    rw [← Option.some.inj ed25519fepowstatusDecodeStartsComplete]
    exact List.mem_range.mpr fit

set_option maxRecDepth 8192 in
theorem return_trace {base : Addr} {c : Invocation base} {s : CPU}
    (w : Working c s) (pc : s.pc = base + 164#64) :
    BorrowedSailTrace (scope base c.cpu).protected s (observePolyCode powerReturnCode s)
      (execute powerReturnCode s) := by
  have frame : ByteArea s (s.reg 2#5) 208 := by
    rw [w.stack, localStack_from_bottom]
    exact w.scratch.slice 64 208 (by decide) (by decide) (by decide)
  have grants (a : Access) (used : a ∈ dataEvents powerReturnCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [powerReturnCode, caller_return_events] at used
    obtain ⟨slot, present, rfl⟩ := List.mem_map.mp used
    have bound := saved_slot_lt slot present
    have word := frame.slice (96 + 8 * slot.index) 8 (by omega) (by omega) (by decide)
    refine ⟨?_, word.ram⟩
    change (((s.reg 2#5 + BitVec.ofNat 64 (96 + 8 * slot.index)).toNat % 8 == 0) &&
      s.mem.canRead (s.reg 2#5 + BitVec.ofNat 64 (96 + 8 * slot.index)) 8) = true
    rw [word.aligned, word.readable]
    rfl
  apply trace_from_window 65 15 powerReturnCode w.wrapper c.even pc (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) grants (by decide +kernel) (by decide +kernel) ?_ w.scopeRights
  intro m j profile fit
  apply ed25519fepowreturnDecodeAtStarts m profile
  rw [← Option.some.inj ed25519fepowreturnDecodeStartsComplete]
  exact List.mem_range.mpr fit

def exitEvents (s : CPU) :=
  (observePolyCode powerOutputCode s ++ observePolyCode [successStatus] (outputStored s)) ++
    observePolyCode powerReturnCode (outputReady s)

private theorem status_effect (t : CPU) :
    (execute [successStatus] t).mem = t.mem ∧
      (execute [successStatus] t).pc = t.pc + 2#64 ∧
      (execute [successStatus] t).reg 10#5 = 0#64 ∧
      ∀ r, r ≠ 10#5 → (execute [successStatus] t).reg r = t.reg r := by
  refine ⟨rfl, rfl, ?_, fun r h => ?_⟩
  · change ((t.advance 2).put 10#5 (t.reg 0#5 + 0#64)).reg 10#5 = _
    simp only [Crypto.RISCV64.reg_put, BitVec.add_zero]
    exact Crypto.RISCV64.reg_zero t
  · change ((t.advance 2).put 10#5 (t.reg 0#5 + 0#64)).reg r = _
    rw [Crypto.RISCV64.reg_put, if_neg h, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl

theorem outputReady_effect (s : CPU) :
    (outputReady s).mem = (outputStored s).mem ∧
      (outputReady s).pc = (outputStored s).pc + 2#64 ∧
      (outputReady s).reg 10#5 = 0#64 ∧
      ∀ r, r ≠ 10#5 → (outputReady s).reg r = (outputStored s).reg r :=
  status_effect (outputStored s)

set_option maxRecDepth 8192 in
theorem exit_trace {base : Addr} {c : Invocation base} {s : CPU}
    (w : Working c s) (pc : s.pc = base + 138#64)
    (permissions : ∀ p, (outputRegion c.cpu).Contains p → s.mem.canWrite p 1 = true) :
    BorrowedSailTrace (scope base c.cpu).protected s (exitEvents s) (returned s) := by
  have store := output_trace w pc permissions
  have effect := output_effect w
  have stored := w.propagate store (effect.preserved _ (by decide))
    (effect.preserved _ (by decide)) (effect.preserved _ (by decide))
  have storedPC : (outputStored s).pc = base + 162#64 := by
    rw [effect.pc, pc, BitVec.add_assoc]
    rfl
  have status := status_trace stored storedPC
  have kept := (outputReady_effect s).2.2.2
  have ready := stored.propagate status (kept _ (by decide)) (kept _ (by decide)) (kept _ (by decide))
  have readyPC : (outputReady s).pc = base + 164#64 := by
    rw [(outputReady_effect s).2.1, storedPC, BitVec.add_assoc]
    rfl
  exact (store.append status).append (return_trace ready readyPC)

theorem ready_saved {base : Addr} {c : Invocation base} {s : CPU} (w : Working c s)
    (savedWords : ∀ i : Fin 13, s.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register) (i : Fin 13) :
    (outputReady s).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
  have effect := output_effect w
  refine (read64_eq_of_cells (n := s.mem) _ (fun j => ?_)).trans (savedWords i)
  rw [(outputReady_effect s).1, effect.memory]
  apply writeWords_outside
  rw [(output_addresses s).2, w.dest]
  apply caller_outside_delta (outputRegion c.cpu) c.outputRAM.noWrap
  intro hit
  apply c.stackOutput _ ⟨?_, hit⟩
  rw [saved_address, ← w.stack, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact scratch_byte w _ (by have := i.isLt; have := j.isLt; omega)

structure ReturnFacts {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : (returned s).pc = c.cpu.reg 1#5
  stack : (returned s).reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, (returned s).reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  status : (returned s).reg 10#5 = 0#64
  output : fieldAt (returned s) (c.cpu.reg 12#5) = accumulator s

private theorem returned_status (s : CPU) : (execute powerReturnCode s).reg 10#5 = s.reg 10#5 :=
  execute_keeps_register _ _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem return_facts {base : Addr} {c : Invocation base} {s : CPU} (w : Working c s)
    (savedWords : ∀ i : Fin 13, s.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register) : ReturnFacts c s := by
  have stored := output_effect w
  have zero := outputReady_effect s
  have sp : (outputReady s).reg 2#5 = localStack c.cpu :=
    (zero.2.2.2 _ (by decide)).trans ((stored.preserved _ (by decide)).trans w.stack)
  have save := ready_saved w savedWords
  have address (i : Fin 13) : frameSlotAddress 96 (outputReady s) (frameSlot i.val) =
      savedBase c.cpu + BitVec.ofNat 64 (8 * i.val) := by
    have slot : ∀ i : Fin 13, (frameSlot i.val).index = i.val := by decide +kernel
    unfold frameSlotAddress savedOffset
    rw [slot i, BitVec.ofNat_add, ← BitVec.add_assoc, sp, ← saved_address]
  have pc : (returned s).pc = c.cpu.reg 1#5 := by
    rw [returned, powerReturnCode, caller_return_pc, sp, ← saved_address]
    have link := save 0
    change (outputReady s).mem.read64 (savedBase c.cpu + 0#64) = c.cpu.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnEven
  refine ⟨pc, ?_, ?_, (returned_status _).trans zero.2.2.1, ?_⟩
  · rw [returned, powerReturnCode, caller_return_stack, sp, localStack]
    bv_omega
  · intro i
    have present : ∀ i : Fin 13, frameSlot i.val ∈ frameSlots := by decide +kernel
    rw [returned, powerReturnCode, caller_return_slot _ _ _ (present i), address]
    exact save i
  · have memory : (returned s).mem = (outputStored s).mem :=
      (caller_return_memory 96 _).trans zero.1
    have value := words_copied stored
    rw [(output_addresses s).1, (output_addresses s).2, w.dest] at value
    exact (field_eq_cells _ _ _ (fun _ => by rw [memory])).trans value

end Crypto.Ed25519.FePow.RISCV64
