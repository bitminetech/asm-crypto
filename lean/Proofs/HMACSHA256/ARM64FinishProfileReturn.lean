import Proofs.HMACSHA256.ARM64FinishProfileResources

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference FinishProfile
open KeyProfile (System)
open Crypto.ARM64.CallFrame (State)
open Crypto.Baseline (Authority Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

theorem ProfileFinishBody.returned {fast : Bool} {os : System} {base : Addr} {s bodyOut : State}
    {inner : ByteList} {k0 : HmacKeyBlock}
    (run : ProfileFinishBody fast os base ⟨enteredState s.cpu 224#64, s.fpcr⟩ bodyOut inner k0)
    (aligned : s.cpu.spAligned = true)
    (localAligned : (s.cpu.sp - 224#64) &&& 15#64 = 0#64)
    (stackWrite : ∀ i : Fin 12, s.cpu.mem.canWrite (s.cpu.sp - 224#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (stackRead : ∀ i : Fin 12, bodyOut.cpu.mem.canRead (bodyOut.cpu.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (macOffSaves : ∀ i : Fin 96, 32 ≤
      (s.cpu.sp - 224#64 + BitVec.ofNat 64 i.val - s.cpu.readReg64 .x2).toNat) :
    ∃ out, runRange finish 0 7 s.cpu = some (enteredState s.cpu 224#64) ∧
      runRange finish 0xa0 7 bodyOut.cpu = some out ∧
      out.sp = s.cpu.sp ∧ out.pc = s.cpu.readReg64 .lr ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.cpu.readReg64 (savedRegister i.val)) ∧
      memoryBytes32 out.mem (s.cpu.readReg64 .x2) = (hmacFinish inner k0).map UInt8.toBitVec ∧
      out.status = .Running ∧ out.mem = bodyOut.cpu.mem ∧ out.readReg64 .x0 = 0#64 ∧
      keyPlatform out = keyPlatform bodyOut.cpu := by
  have sp : bodyOut.cpu.sp = s.cpu.sp - 224#64 := run.sp
  have mac : (enteredState s.cpu 224#64).readReg64 .x2 = s.cpu.readReg64 .x2 := by
    simp (config := { decide := true }) [enteredState, Arm64.Reg.x2, Arm64.Reg.x29,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  have savedCells (i : Fin 96) :
      bodyOut.cpu.mem.cells (bodyOut.cpu.sp + BitVec.ofNat 64 i.val) =
        (frameMem s.cpu 224#64).cells (bodyOut.cpu.sp + BitVec.ofNat 64 i.val) := by
    let start := enteredState s.cpu 224#64
    rw [run.sp]
    apply run.frame
    · have address : start.sp + BitVec.ofNat 64 i.val - finishSHAStart fast start =
          BitVec.ofNat 64 (finishSHALower fast + i.val) := by
        let base := finishSHAStart fast start
        have frame : base + BitVec.ofNat 64 (finishSHALower fast) = start.sp := BitVec.sub_add_cancel _ _
        calc
          _ = base + BitVec.ofNat 64 (finishSHALower fast) + BitVec.ofNat 64 i.val - base := by rw [frame]
          _ = _ := by rw [BitVec.add_assoc, address_delta, BitVec.ofNat_add]
      have bound : finishSHALower fast ≤ 416 := by cases fast <;> decide
      rw [address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      omega
    · exact outside_span_of_offset _ _ 96 24 (.inl i.isLt) (by decide) (by have := i.isLt; omega)
    · exact outside_span_of_offset _ _ 120 64 (.inl (by have := i.isLt; omega)) (by decide)
        (by have := i.isLt; omega)
    · exact outside_span_of_offset _ _ 184 32 (.inl (by have := i.isLt; omega)) (by decide)
        (by have := i.isLt; omega)
    · rw [mac]
      exact macOffSaves i
  have bodyAligned : bodyOut.cpu.spAligned = true := by
    simp [Arm64.State.spAligned, sp, localAligned]
  have word (i : Fin 12) : bodyOut.cpu.mem.read64 (bodyOut.cpu.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.cpu.readReg64 (savedRegister i.val) := by
    calc
      _ = (frameMem s.cpu 224#64).read64 (bodyOut.cpu.sp + BitVec.ofNat 64 (8 * i.val)) := by
        apply read64_eq_of_cells
        intro j
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact savedCells ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
      _ = _ := by
        rw [sp, frameMem]
        exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  refine ⟨restoreState bodyOut.cpu 224#64, enter_finish s.cpu aligned localAligned stackWrite,
    (returns bodyOut.cpu bodyAligned stackRead).2.2, ?_, word ⟨1, by decide⟩, ?_, ?_, run.outerResult.live, rfl, ?_, ?_⟩
  · change bodyOut.cpu.sp + 224#64 = _
    rw [sp, BitVec.sub_add_cancel]
  · intro i
    rw [restored_register]
    exact word i
  · change memoryBytes32 bodyOut.cpu.mem (s.cpu.readReg64 .x2) = _
    rw [← mac]
    exact run.digest

  · simpa (config := { decide := true }) [restoreState, restoreRegs, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x0, Arm64.Reg.sp, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
      Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28]
      using run.outerResult.status
  · simp (config := { decide := true }) [keyPlatform, restoreState, restoreRegs, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.sp, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
      Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28]

end Crypto.HMACSHA256.ARM64
