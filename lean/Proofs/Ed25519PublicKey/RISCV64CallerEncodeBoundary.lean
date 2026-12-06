import Proofs.Ed25519PublicKey.RISCV64CallerEncodeCalls

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.X25519.Mul.RISCV64 (Window fitsWindow keepsWindows)
open Crypto.ARM64.Imported (caller_write_of_bytes)

structure EncodeDestination (s : CPU) (p : Addr) : Prop where
  ram : RAMWindow p 32
  aligned : p.toNat % 8 = 0
  write : ∀ j < 32, s.mem.canWrite (p + BitVec.ofNat 64 j) 1 = true

theorem EncodeDestination.follow {s t : CPU} {p : Addr} {P : Addr → Prop}
    (dst : EncodeDestination s p) (ran : BorrowedPhase P s t) : EncodeDestination t p := by
  refine ⟨dst.ram, dst.aligned, ?_⟩
  intro j fit
  change t.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
  rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm ran.permissions]
  exact dst.write j fit

private theorem slotInBounds (slot : FrameSlot) (h : slot ∈ frameSlots) : slot.index < 13 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show frameSlots.all (fun f => decide (f.index < 13)) = true by decide +kernel) slot h)

set_option maxRecDepth 8192 in
theorem encodeEntry_fromMemory {s : CPU}
    (text : CallerText encodeInstructions s.pc 158 s) (even : s.pc.toNat % 2 = 0)
    (frame : PointByteArea s (reservedStack s 96) 208) :
    SegmentAccess encodeEntryImage encodeEntryCode s (encodeSaved s) := by
  have split : encodeEntryImage ++ encodeInstructions.drop 16 = encodeInstructions := List.take_append_drop _ _
  have grant (a : Access) (h : a ∈ dataEvents encodeEntryCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    unfold encodeEntryCode at h
    rw [dataEvents_append] at h
    have empty (u : CPU) : dataEvents [Crypto.Poly1305.RISCV64.scalar (.add 8 0 10) 2,
        Crypto.Poly1305.RISCV64.scalar (.add 9 0 11) 2] u = [] := rfl
    rw [empty, List.append_nil, caller_enter_data] at h
    obtain ⟨slot, present, rfl⟩ := List.mem_map.mp h
    have fit := slotInBounds slot present
    exact frame.writeWord (96 + 8 * slot.index) (by omega) (by omega)
  exact segmentFromLoadedText s.pc [] encodeEntryImage (encodeInstructions.drop 16) encodeEntryCode
    (by simp [Crypto.Keccak256.byteLength]) even (by rw [List.nil_append, split]; exact text.loaded)
    158 text.ram text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

private abbrev freeze := Crypto.Ed25519.Freeze.RISCV64.program
private abbrev freezeWindows : List Window := [⟨11,32,false⟩, ⟨10,32,true⟩]

set_option maxRecDepth 8192 in
theorem encoderFreeze_fromMemory {s : CPU}
    (text : CallerText freezeImage s.pc 186 s) (even : s.pc.toNat % 2 = 0)
    (input : PointByteArea s (s.reg 11#5) 32) (output : PointByteArea s (s.reg 10#5) 32) :
    SegmentAccess freezeImage freeze s (freezeReturned s) := by
  have windows : freeze.all (fun op => fitsWindow freezeWindows op && keepsWindows freezeWindows op) = true :=
    by decide +kernel
  have allowed : ∀ w ∈ freezeWindows, Window.permitted w s := by
    intro w h
    simp only [freezeWindows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨input.aligned, input.fullRead⟩
    · exact ⟨output.aligned, output.fullWrite⟩
  have ram : ∀ w ∈ freezeWindows, RAMWindow (s.reg w.reg) w.bytes := by
    intro w h
    simp only [freezeWindows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact input.ram
    · exact output.ram
  exact segmentFromLoadedText s.pc [] freezeImage [] freeze
    (by simp [Crypto.Keccak256.byteLength]) even (by simpa only [List.nil_append, List.append_nil] using text.loaded)
    186 text.ram text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (dataPermissionsOfWindows s _ _ windows allowed) (dataRAMOfWindows s _ _ windows ram)

private theorem finishEvents (s : CPU) : dataEvents encodeFinishCode s =
    [.read (s.reg 2#5 + 32#64) .double, .read (s.reg 2#5 + 88#64) .double,
      .read (s.reg 2#5 + 64#64) .double, .write (s.reg 8#5) .double,
      .read (s.reg 2#5 + 72#64) .double, .write (s.reg 8#5 + 8#64) .double,
      .read (s.reg 2#5 + 80#64) .double, .write (s.reg 8#5 + 16#64) .double,
      .read (s.reg 2#5 + 88#64) .double, .write (s.reg 8#5 + 24#64) .double,
      .write (s.reg 8#5 + 24#64) .double] := by
  simp (config := {decide := true}) [encodeFinishCode, show List.range 4 = [0, 1, 2, 3] from rfl, encodeOutputWord, dataEvents_append, dataEvents, execute,
    Crypto.Poly1305.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write, BitVec.ofNat_add]

private theorem EncodeDestination.writeWord {s : CPU} {p : Addr} (out : EncodeDestination s p)
    (off : Nat) (fit : off + 8 ≤ 32) (aligned : off % 8 = 0) :
    let a := Access.write (p + BitVec.ofNat 64 off) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  have room := out.ram.offset (k := off) (size := 8) fit (by decide)
  have within : off < 2^64 := by omega
  have offsetAlign : (BitVec.ofNat 64 off).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt within, aligned]
  have address := aligned_add _ _ out.aligned offsetAlign
  have permits (j : Nat) (h : j < 8) :
      s.mem.canWrite (p + BitVec.ofNat 64 off + BitVec.ofNat 64 j) 1 = true := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact out.write _ (by omega)
  have slot : s.mem.canWrite (p + BitVec.ofNat 64 off) 8 = true := caller_write_of_bytes _ _ _ permits
  exact ⟨by change ((_ % 8 == 0) && s.mem.canWrite _ 8) = true; rw [address, slot]; rfl, room⟩

set_option maxRecDepth 8192 in
theorem encodeFinish_fromMemory {s : CPU} {base : Addr}
    (text : CallerText encodeInstructions base 158 s) (pc : s.pc = base + 88#64)
    (even : base.toNat % 2 = 0) (frame : PointByteArea s (s.reg 2#5) 96)
    (output : EncodeDestination s (s.reg 8#5)) :
    SegmentAccess encodeFinishImage encodeFinishCode s (execute encodeFinishCode s) := by
  have split : encodeInstructions.take 35 ++ encodeFinishImage ++ encodeInstructions.drop 48 =
      encodeInstructions := by decide +kernel
  have grant (a : Access) (h : a ∈ dataEvents encodeFinishCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [finishEvents] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame.readWord 32 (by decide) (by decide)
    · exact frame.readWord 88 (by decide) (by decide)
    · exact frame.readWord 64 (by decide) (by decide)
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        using output.writeWord 0 (by decide) (by decide)
    · exact frame.readWord 72 (by decide) (by decide)
    · exact output.writeWord 8 (by decide) (by decide)
    · exact frame.readWord 80 (by decide) (by decide)
    · exact output.writeWord 16 (by decide) (by decide)
    · exact frame.readWord 88 (by decide) (by decide)
    · exact output.writeWord 24 (by decide) (by decide)
    · exact output.writeWord 24 (by decide) (by decide)
  exact segmentFromLoadedText base (encodeInstructions.take 35) encodeFinishImage (encodeInstructions.drop 48)
    encodeFinishCode pc (by rw [pc]; exact forwardEven base 88 even (by decide)) (by rw [split]; exact text.loaded)
    158 text.ram text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

set_option maxRecDepth 8192 in
theorem encodeReturn_fromMemory {s : CPU} {base : Addr}
    (text : CallerText encodeInstructions base 158 s) (pc : s.pc = base + 126#64) (even : base.toNat % 2 = 0)
    (frame : PointByteArea s (s.reg 2#5 + 96#64) 104) :
    SegmentAccess encodeReturnImage encodeReturnCode s (execute encodeReturnCode s) := by
  have split : encodeInstructions.take 48 ++ encodeReturnImage = encodeInstructions := List.take_append_drop _ _
  have grant (a : Access) (h : a ∈ dataEvents encodeReturnCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    unfold encodeReturnCode at h
    rw [callerLeaveData] at h
    obtain ⟨slot, found, eq⟩ := List.mem_map.mp h
    have fit := slotInBounds slot found
    subst a
    change (Access.read (s.reg 2#5 + savedOffset 96 slot) .double).permitted s.mem = true ∧
      RAMWindow (s.reg 2#5 + savedOffset 96 slot) 8
    rw [savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact frame.readWord (8 * slot.index) (by omega) (by omega)
  exact segmentFromLoadedText base (encodeInstructions.take 48) encodeReturnImage []
    encodeReturnCode pc (by rw [pc]; exact forwardEven base 126 even (by decide))
    (by rw [List.append_nil, split]; exact text.loaded) 158 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
