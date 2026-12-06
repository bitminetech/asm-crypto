import Proofs.Ed25519FePow.RISCV64CallResult
import Proofs.Ed25519PublicKey.RISCV64CallerPowerEntry

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText ExponentWordMemory PointByteArea PointByteArea.writeWord
  pointSnapshot_data pointSnapshot_keepsReg powerSetAccumulator segmentFromLoadedText snapshotCode)

def entryImage := instructions.take 30

structure PowerEntryMemory (s : CPU) : Prop where
  text : CallerText instructions s.pc 178 s
  even : s.pc.toNat % 2 = 0
  frame : PointByteArea s (reservedStack s 64) 176
  source : ∀ i : Fin 4, ExponentWordMemory s (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val))

private theorem savedSlot (slot : FrameSlot) (used : slot ∈ frameSlots) : slot.index < 13 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot used)

private theorem powerInitData (s : CPU) :
    dataEvents powerSetAccumulator s =
      [.write (s.reg 2#5 + 32#64) .double, .write (s.reg 2#5 + 40#64) .double,
        .write (s.reg 2#5 + 48#64) .double, .write (s.reg 2#5 + 56#64) .double] := by
  simp (config := {decide := true}) [powerSetAccumulator, dataEvents,
    Crypto.SHA512Block.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write]

theorem snapshot_stack (s : CPU) : (powerSnapshotStart s).reg 2#5 = reservedStack s 64 := by
  have saved : (powerSaved s).reg 2#5 = reservedStack s 64 := by
    unfold powerSaved CPU.reg
    rw [(caller_enter_execution s 64).1]
    change (s.put 2#5 (reservedStack s 64)).reg 2#5 = _
    simp
  exact (execute_keeps_register powerArguments _ _ (by decide +kernel)).trans saved

theorem snapshot_source (s : CPU) : (powerSnapshotStart s).reg 10#5 = s.reg 10#5 := by
  have a := execute_keeps_register powerArguments (powerSaved s) 10#5 (by decide +kernel)
  have b := execute_keeps_register (callerEnter 64) s 10#5 (by decide +kernel)
  exact a.trans b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
private theorem powerEntry_grants {s : CPU} (entry : PowerEntryMemory s)
    (a : Access) (member : a ∈ dataEvents powerSetup s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let snapped := powerSnapshotStart s
  let seeded := execute (snapshotCode 10#5 0 4) snapped
  have plus : powerSetup = callerEnter 64 ++ powerArguments ++ snapshotCode 10#5 0 4 ++ powerSetAccumulator := rfl
  have none (s : CPU) : dataEvents powerArguments s = [] := rfl
  rw [plus, dataEvents_append, dataEvents_append, dataEvents_append, none] at member
  simp only [List.mem_append, List.not_mem_nil, or_false, execute_append] at member
  rcases member with (save | snap) | init
  · rw [caller_enter_data] at save
    obtain ⟨slot, used, rfl⟩ := List.mem_map.mp save
    have bound := savedSlot slot used
    exact entry.frame.writeWord (64 + 8 * slot.index) (by omega) (by omega)
  · have seen : a ∈ dataEvents (snapshotCode 10#5 0 4) snapped := snap
    obtain ⟨i, fit, read | write⟩ := pointSnapshot_data snapped 10#5 (by decide) 0 4 a seen
    · rw [read, snapshot_source]
      have ready := entry.source ⟨i, fit⟩
      refine ⟨?_, ready.ram⟩
      change (((s.reg 10#5 + BitVec.ofNat 64 (8 * i)).toNat % 8 == 0) &&
        s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 (8 * i)) 8) = true
      rw [ready.aligned, ready.read]
      rfl
    · rw [write, snapshot_stack]
      simpa only [Nat.zero_add] using entry.frame.writeWord (8 * i) (by omega) (by omega)
  · have seen : a ∈ dataEvents powerSetAccumulator seeded := init
    have stack : seeded.reg 2#5 = reservedStack s 64 :=
      (pointSnapshot_keepsReg snapped 10#5 0 2#5 (by decide) 4).trans (snapshot_stack s)
    rw [powerInitData, stack] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact entry.frame.writeWord 32 (by decide) (by decide)
    · exact entry.frame.writeWord 40 (by decide) (by decide)
    · exact entry.frame.writeWord 48 (by decide) (by decide)
    · exact entry.frame.writeWord 56 (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem entry_from_memory {s : CPU} (entry : PowerEntryMemory s) :
    SegmentAccess entryImage powerSetup s (powerEntered s) := by
  have split : entryImage ++ instructions.drop 30 = instructions := List.take_append_drop _ _
  exact segmentFromLoadedText s.pc [] entryImage (instructions.drop 30) powerSetup
    (by simp [Crypto.Keccak256.byteLength]) entry.even (by rw [List.nil_append, split]; exact entry.text.loaded)
    178 entry.text.ram entry.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (powerEntry_grants entry a h).1) (fun a h => (powerEntry_grants entry a h).2)

end Crypto.Ed25519.FePow.RISCV64
