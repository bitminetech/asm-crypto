import Proofs.Ed25519PublicKey.RISCV64PointFieldMemory
import Proofs.Ed25519PublicKey.RISCV64SHABlockFrameAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width InRegion)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

private theorem slotInFrame (slot : FrameSlot) (here : slot ∈ frameSlots) : slot.index < 13 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot here)

private theorem pointSavedOffset (s : CPU) (locals : Nat) :
    reservedStack s locals + BitVec.ofNat 64 locals = savedBase s := by
  unfold reservedStack savedBase
  rw [Nat.add_comm locals 112, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem saveOffsets (f : PointOperation) (s : CPU) :
    dataEvents f.saveCode s = frameSlots.map (fun slot =>
      Access.write (savedBase s + wordOffset slot.index) .double) := by
  have events (locals : Nat) : dataEvents (callerEnter locals) s = frameSlots.map (fun slot =>
      Access.write (savedBase s + wordOffset slot.index) .double) := by
    rw [caller_enter_data]
    apply List.map_congr_left
    intro slot _
    rw [savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc, pointSavedOffset _ locals]
    rfl
  cases f
  · change dataEvents (wideEnter 576) s = _
    unfold wideEnter
    rw [wideFrameEvents (s := s) (t := s) ⟨rfl, rfl⟩ _ (by decide +kernel)]
    exact events 576
  · exact events 384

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

theorem callerLeaveData (n : Nat) (s : CPU) :
    dataEvents (callerLeave n) s = frameSlots.map (fun slot =>
      Access.read (s.reg 2#5 + savedOffset n slot) .double) := by
  unfold callerLeave
  rw [dataEvents_append]
  have noData (u : CPU) : dataEvents
      [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (n + 112))) 2,
        Crypto.Poly1305.RISCV64.scalar .ret 2] u = [] := rfl
  rw [noData, List.append_nil, loadSlots _ _ _ (by decide +kernel)]
  rfl

theorem pointCoreReturnEvents (f : PointOperation) (s : CPU) :
    dataEvents f.returnCode s = frameSlots.map (fun slot =>
      Access.read (s.reg 2#5 + savedOffset f.locals slot) .double) := by
  cases f
  · change dataEvents (wideLeave 576) s = _
    unfold wideLeave
    rw [wideFrameEvents (s := s) (t := s) ⟨rfl, rfl⟩ _ (by decide +kernel)]
    exact callerLeaveData 576 s
  · exact callerLeaveData 384 s

private theorem saveImageFit (f : PointOperation) :
    byteLength f.firstImage + 2 ≤ pointCoreExtent f ∧
      (∀ x ∈ f.firstImage, ChunkPacked x) := by
  cases f <;> unfold ChunkPacked <;> decide +kernel

private theorem returnImageFit (f : PointOperation) :
    byteLength (f.code.take (f.code.length - 15)) + byteLength f.returnImage + 2 ≤ pointCoreExtent f ∧
      (∀ x ∈ f.returnImage, ChunkPacked x) := by
  cases f <;> unfold ChunkPacked <;> decide +kernel

set_option maxRecDepth 8192 in
theorem pointCoreSave_fromMemory {f : PointOperation} {s : CPU}
    (text : CallerText f.code s.pc (pointCoreExtent f) s) (even : s.pc.toNat % 2 = 0)
    (frame : PointByteArea s (savedBase s) 104) :
    SegmentAccess f.firstImage f.saveCode s (pointSaved f s) := by
  have image : f.firstImage ++ f.code.drop 14 = f.code := List.take_append_drop _ _
  have access (a : Access) (inside : a ∈ dataEvents f.saveCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [saveOffsets] at inside
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp inside
    have small := slotInFrame slot member
    have bounded : InRegion (savedBase s) 104 (savedBase s + wordOffset slot.index) .double :=
      ⟨8 * slot.index, by change 8 * slot.index + 8 ≤ 104; omega, by change 8 * slot.index % 8 = 0; omega, rfl⟩
    exact ⟨bounded.permitted_write frame.aligned (caller_write_of_bytes _ _ _ frame.write),
      frame.ram.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
  exact segmentFromLoadedText s.pc [] f.firstImage (f.code.drop 14) f.saveCode
    (by simp [byteLength]) even (by rw [List.nil_append, image]; exact text.loaded)
    _ text.ram text.exec (by simpa only [byteLength, List.flatMap_nil, List.length_nil, Nat.zero_add] using (saveImageFit f).1)
    (saveImageFit f).2 (fun a h => (access a h).1) (fun a h => (access a h).2)

set_option maxRecDepth 8192 in
theorem pointCoreReturn_fromMemory {f : PointOperation} {base : Addr} {s : CPU}
    (text : CallerText f.code base (pointCoreExtent f) s)
    (pc : s.pc = base + BitVec.ofNat 64 (byteLength (f.code.take (f.code.length - 15))))
    (even : s.pc.toNat % 2 = 0)
    (frame : PointByteArea s (s.reg 2#5 + BitVec.ofNat 64 f.locals) 104) :
    SegmentAccess f.returnImage f.returnCode s (execute f.returnCode s) := by
  have image : f.code.take (f.code.length - 15) ++ f.returnImage = f.code := List.take_append_drop _ _
  have access (a : Access) (inside : a ∈ dataEvents f.returnCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [pointCoreReturnEvents] at inside
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp inside
    have small := slotInFrame slot member
    rw [savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc]
    have bounded : InRegion (s.reg 2#5 + BitVec.ofNat 64 f.locals) 104
        (s.reg 2#5 + BitVec.ofNat 64 f.locals + wordOffset slot.index) .double :=
      ⟨8 * slot.index, by change 8 * slot.index + 8 ≤ 104; omega, by change 8 * slot.index % 8 = 0; omega, rfl⟩
    exact ⟨bounded.permitted_read frame.aligned (caller_read_of_bytes _ _ _ frame.read),
      frame.ram.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
  exact segmentFromLoadedText base (f.code.take (f.code.length - 15)) f.returnImage [] f.returnCode
    pc even (by rw [List.append_nil, image]; exact text.loaded)
    _ text.ram text.exec (returnImageFit f).1 (returnImageFit f).2
    (fun a h => (access a h).1) (fun a h => (access a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
