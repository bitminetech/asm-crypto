import Proofs.SHA512Blocks.RISCV64Entry
import Proofs.SHA512OneShot.RISCV64BlockLoopAdmission

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText shaReadFromBytes)

private abbrev image := Image.RISCV64

private theorem frameSave_rights (s : CPU) (stackWordAligned : (savedBase s).toNat % 8 = 0)
    (stackRAM : RAMWindow (savedBase s) 104) (stackWrite : s.mem.canWrite (savedBase s) 104 = true) (a : Access)
    (present : a ∈ dataEvents (callerEnter 0) s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [caller_enter_data] at present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  have bound : slot.index < 13 := by
    have checked : List.all frameSlots (fun item : FrameSlot => decide (item.index < 13)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked slot member)
  have shape : reservedStack s 0 + savedOffset 0 slot = savedBase s + BitVec.ofNat 64 (8 * slot.index) := by
    simp [reservedStack, savedBase, savedOffset]
  simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq, shape]
  have offsetAligned : (BitVec.ofNat 64 (8 * slot.index)).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat]
    omega
  refine ⟨⟨aligned_add _ _ stackWordAligned offsetAligned, ?_⟩,
    stackRAM.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp stackWrite _ (by omega)

private theorem wideDataStep {s t : CPU} (same : FrameDataEqual s t) (op : Op) (frame : frameOp op = true) :
    ((wideFrameOp op).accesses s).drop 1 = (op.accesses t).drop 1 := by
  have reg (r : Crypto.RISCV64.Reg) : s.reg r = t.reg r := by simp [CPU.reg, same.1]
  cases op with
  | core chacha =>
    cases chacha with
    | core hmac =>
      cases hmac with
      | scalar instr =>
        obtain ⟨op, len⟩ := instr
        cases op <;> simp only [frameOp, Bool.false_eq_true] at frame
        all_goals simp only [wideFrameOp, Crypto.SHA512Block.RISCV64.scalar, Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
          Crypto.RISCV64.Op.accesses, List.drop_succ_cons, List.drop_zero, reg]
      | sub | lui | jal => cases frame
    | addImmediateWord => cases frame
  | mul | sltu => cases frame

theorem wideFrameEvents {s t : CPU} (same : FrameDataEqual s t) (code : List Op)
    (frame : code.all frameOp = true) : dataEvents (code.map wideFrameOp) s = dataEvents code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons instruction tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at frame
    simp only [List.map_cons, dataEvents, wideDataStep same instruction frame.1,
      ih (same.step instruction frame.1) frame.2]

private theorem wideSave_dataEvents (s : CPU) :
    dataEvents (wideEnter 640) s = dataEvents (callerEnter 0) s := by
  unfold wideEnter
  rw [wideFrameEvents (s := s) (t := s) ⟨rfl, rfl⟩ _ (by decide +kernel), caller_enter_data, caller_enter_data]
  apply List.map_congr_left
  intro slot _
  have addr : reservedStack s 640 + savedOffset 640 slot = reservedStack s 0 + savedOffset 0 slot := by
    unfold savedOffset
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have base : reservedStack s 640 + BitVec.ofNat 64 640 = savedBase s := local_saved_base s
    rw [base]
    simp [reservedStack, savedBase]
  rw [addr]

structure SHACompressorSaveMemory (s : CPU) : Prop where
  text : CallerText image s.pc 1540 s
  even : s.pc.toNat % 2 = 0
  aligned : (savedBase s).toNat % 8 = 0
  frame : RAMWindow (savedBase s) 104
  write : s.mem.canWrite (savedBase s) 104 = true

set_option maxRecDepth 8192 in
theorem seedCompressorSave_fromMemory (s : CPU) (entry : SHACompressorSaveMemory s) :
    SegmentAccess blockSaveImage (wideEnter 640) s (saved s) := by
  have grants (a : Access) (present : a ∈ dataEvents (wideEnter 640) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 :=
    frameSave_rights s entry.aligned entry.frame entry.write a (wideSave_dataEvents s ▸ present)
  exact segmentFromLoadedText s.pc [] blockSaveImage (image.drop 14) (wideEnter 640)
    (by simp [byteLength]) entry.even
    (by rw [List.nil_append]; exact (List.take_append_drop 14 image).symm ▸ entry.text.loaded)
    1540 entry.text.ram entry.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grants a h).1) (fun a h => (grants a h).2)

structure SHACompressorReturnMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 1540 s
  pc : s.pc = base + 1480#64
  even : s.pc.toNat % 2 = 0
  ram : RAMWindow (s.reg 2#5 + 640#64) 104
  aligned : (s.reg 2#5 + 640#64).toNat % 8 = 0
  read : ∀ j < 104, s.mem.canRead (s.reg 2#5 + 640#64 + BitVec.ofNat 64 j) 1 = true

private theorem compressorReturn_data (s : CPU) :
    dataEvents (wideLeave 640) s = frameSlots.map (fun slot => .read (frameSlotAddress 640 s slot) .double) := by
  unfold wideLeave
  rw [wideFrameEvents (s := s) (t := s) ⟨rfl, rfl⟩ _ (by decide +kernel), caller_return_events]

set_option maxRecDepth 8192 in
theorem seedSHACompressorReturn_fromMemory {base : Addr} {s : CPU} (entry : SHACompressorReturnMemory base s) :
    SegmentAccess blockReturnImage (wideLeave 640) s (execute (wideLeave 640) s) := by
  have split : image.take 421 ++ blockReturnImage ++ image.drop 436 = image := by decide +kernel
  have grants (a : Access) (h : a ∈ dataEvents (wideLeave 640) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [compressorReturn_data] at h
    obtain ⟨slot, member, rfl⟩ := List.mem_map.mp h
    have checked : List.all frameSlots (fun slot : FrameSlot => decide (slot.index < 13)) = true := by decide +kernel
    have fit := of_decide_eq_true (List.all_eq_true.mp checked slot member)
    have pos : frameSlotAddress 640 s slot = s.reg 2#5 + 640#64 + wordOffset slot.index := by
      unfold frameSlotAddress savedOffset wordOffset
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq, pos]
    have even : (wordOffset slot.index).toNat % 8 = 0 := by
      rw [wordOffset, BitVec.toNat_ofNat]
      omega
    refine ⟨⟨aligned_add _ _ entry.aligned even, ?_⟩,
      entry.ram.offset (k := 8 * slot.index) (size := 8) (by omega) (by decide)⟩
    apply shaReadFromBytes
    intro j bound
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.read _ (by omega)
  exact segmentFromLoadedText base (image.take 421) blockReturnImage (image.drop 436) (wideLeave 640)
    entry.pc entry.even (by rw [split]; exact entry.text.loaded) 1540 entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grants a h).1) (fun a h => (grants a h).2)

end Crypto.SHA512Blocks.RISCV64
