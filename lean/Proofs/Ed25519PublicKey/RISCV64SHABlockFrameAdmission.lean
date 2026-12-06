import Proofs.Ed25519PublicKey.RISCV64SHACompressorDispatch

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Keccak256 (byteLength)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.blocks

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
  text : CallerText image s.pc 1536 s
  even : s.pc.toNat % 2 = 0
  aligned : (savedBase s).toNat % 8 = 0
  frame : RAMWindow (savedBase s) 104
  write : s.mem.canWrite (savedBase s) 104 = true

set_option maxRecDepth 8192 in
theorem seedCompressorSave_fromMemory (s : CPU) (entry : SHACompressorSaveMemory s) :
    SegmentAccess blockSaveImage (wideEnter 640) s (blockSaved s) := by
  have grants (a : Access) (present : a ∈ dataEvents (wideEnter 640) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 :=
    seedFrameSave_rights s entry.aligned entry.frame entry.write a (wideSave_dataEvents s ▸ present)
  exact segmentFromLoadedText s.pc [] blockSaveImage (image.drop 14) (wideEnter 640)
    (by simp [byteLength]) entry.even
    (by rw [List.nil_append]; exact (List.take_append_drop 14 image).symm ▸ entry.text.loaded)
    1536 entry.text.ram entry.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grants a h).1) (fun a h => (grants a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
