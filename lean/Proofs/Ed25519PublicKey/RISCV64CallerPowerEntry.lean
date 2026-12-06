import Proofs.Ed25519PublicKey.RISCV64CallerPowerLoop
import Proofs.Ed25519PublicKey.RISCV64PowerEntryGeometry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

theorem PointByteArea.readWord {s : CPU} {base : Addr} {bytes : Nat} (area : PointByteArea s base bytes)
    (off : Nat) (fit : off + 8 ≤ bytes) (aligned : off % 8 = 0) :
    let a := Access.read (base + BitVec.ofNat 64 off) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let word := area.slice off 8 fit aligned (by decide)
  have ok : (((base + BitVec.ofNat 64 off).toNat % 8 == 0) &&
      s.mem.canRead (base + BitVec.ofNat 64 off) 8) = true := by
    rw [word.aligned, word.fullRead]
    rfl
  exact ⟨ok, word.ram⟩

theorem PointByteArea.writeWord {s : CPU} {base : Addr} {bytes : Nat} (area : PointByteArea s base bytes)
    (off : Nat) (fit : off + 8 ≤ bytes) (aligned : off % 8 = 0) :
    let a := Access.write (base + BitVec.ofNat 64 off) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let word := area.slice off 8 fit aligned (by decide)
  have ok : (((base + BitVec.ofNat 64 off).toNat % 8 == 0) &&
      s.mem.canWrite (base + BitVec.ofNat 64 off) 8) = true := by
    rw [word.aligned, word.fullWrite]
    rfl
  exact ⟨ok, word.ram⟩

structure PowerEntryMemory (s : CPU) : Prop where
  text : CallerText powerInstructions s.pc 178 s
  even : s.pc.toNat % 2 = 0
  frame : PointByteArea s (reservedStack s 64) 176
  source : PointByteArea s (s.reg 10#5) 32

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

theorem powerSnapshot_source (s : CPU) : (powerSnapshotStart s).reg 10#5 = s.reg 10#5 := by
  have a := execute_keeps_register powerEntryArgs (powerEntrySaved s) 10#5 (by decide +kernel)
  have b := execute_keeps_register (callerEnter 64) s 10#5 (by decide +kernel)
  exact a.trans b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
private theorem powerEntry_grants {s : CPU} (entry : PowerEntryMemory s)
    (a : Access) (member : a ∈ dataEvents powerEntryCode s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let snapped := powerSnapshotStart s
  let seeded := execute (snapshotCode 10#5 0 4) snapped
  have plus : powerEntryCode = callerEnter 64 ++ powerEntryArgs ++ snapshotCode 10#5 0 4 ++ powerSetAccumulator := rfl
  have none (s : CPU) : dataEvents powerEntryArgs s = [] := rfl
  rw [plus, dataEvents_append, dataEvents_append, dataEvents_append, none] at member
  simp only [List.mem_append, List.not_mem_nil, or_false, execute_append] at member
  rcases member with (save | snap) | init
  · rw [caller_enter_data] at save
    obtain ⟨slot, used, rfl⟩ := List.mem_map.mp save
    have bound := savedSlot slot used
    exact entry.frame.writeWord (64 + 8 * slot.index) (by omega) (by omega)
  · have seen : a ∈ dataEvents (snapshotCode 10#5 0 4) snapped := snap
    obtain ⟨i, fit, read | write⟩ := pointSnapshot_data snapped 10#5 (by decide) 0 4 a seen
    · rw [read, powerSnapshot_source]
      exact entry.source.readWord (8 * i) (by omega) (by omega)
    · rw [write, snapshot_start_stack]
      simpa only [Nat.zero_add] using entry.frame.writeWord (8 * i) (by omega) (by omega)
  · have seen : a ∈ dataEvents powerSetAccumulator seeded := init
    have stack : seeded.reg 2#5 = reservedStack s 64 :=
      (pointSnapshot_keepsReg snapped 10#5 0 2#5 (by decide) 4).trans (snapshot_start_stack s)
    rw [powerInitData, stack] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact entry.frame.writeWord 32 (by decide) (by decide)
    · exact entry.frame.writeWord 40 (by decide) (by decide)
    · exact entry.frame.writeWord 48 (by decide) (by decide)
    · exact entry.frame.writeWord 56 (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem powerEntry_fromMemory {s : CPU} (entry : PowerEntryMemory s) :
    SegmentAccess powerEntryImage powerEntryCode s (powerEntered s) := by
  have split : powerEntryImage ++ powerInstructions.drop 30 = powerInstructions := List.take_append_drop _ _
  exact segmentFromLoadedText s.pc [] powerEntryImage (powerInstructions.drop 30) powerEntryCode
    (by simp [Crypto.Keccak256.byteLength]) entry.even (by rw [List.nil_append, split]; exact entry.text.loaded)
    178 entry.text.ram entry.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (powerEntry_grants entry a h).1) (fun a h => (powerEntry_grants entry a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
