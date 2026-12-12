import Proofs.KzgBitReversal.ARM64Scan
import Proofs.KzgBitReversal.ARM64Zero

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.KzgCellIndices.ARM64 (run_append)

def invocationCode (bits stride : Nat) : List Arm64.Instr :=
  [zeroSize] ++ (if stride = 0 then [] else setup ++ scanCode bits stride (2 ^ bits) 0) ++ finish

structure SerialResult (bits stride : Nat) (s out : Arm64.State) : Prop where
  result : entries (bits := bits) (stride := stride) (s.readReg64 .x0) out.mem.read8 =
    reference (entries (s.readReg64 .x0) s.mem.read8)
  status : out.readReg64 .x0 = 0
  returns : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  live : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem serial_call (bits stride : Nat) (s : Arm64.State)
    (bitsPositive : 0 < bits) (bitsFit : bits < 64)
    (multiple : stride % 16 = 0) (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (size : s.readReg64 .x2 = BitVec.ofNat 64 stride)
    (length : s.readReg64 .x1 = BitVec.ofNat 64 (2 ^ bits))
    (allowed : arenaGrants (s.readReg64 .x0) bits stride s.mem) :
    SerialResult bits stride s (runDecoded (invocationCode bits stride) s) := by
  by_cases empty : stride = 0
  · subst stride
    have zero : s.readReg64 .x2 = 0#64 := size
    rw [show invocationCode bits 0 = ([zeroSize] ++ finish) by rfl, zero_size_outcome s zero]
    exact ⟨by funext row byte; exact Fin.elim0 byte, by
      simp [Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0], rfl, rfl, rfl⟩
  · let checked := runDecoded [zeroSize] s
    let ready := runDecoded setup checked
    let finished := runDecoded (scanCode bits stride (2 ^ bits) 0) ready
    obtain ⟨_, guardMemory, guardRegs, guardLive, guardSP⟩ := skip_effect s
    change checked.regs = s.regs at guardRegs
    change checked.sp = s.sp at guardSP
    have frame (r : Arm64.Reg) : checked.readReg64 r = s.readReg64 r := by
      cases r <;> simp [Arm64.State.readReg64, guardRegs, guardSP]
    obtain ⟨shift, count, _, initMemory, initLive, initSP, initBase, initLength, initStride,
      initLink⟩ := setup_effect checked bits bitsPositive bitsFit ((frame .x1).trans length)
    have base : ready.readReg64 .x0 = s.readReg64 .x0 := initBase.trans (frame .x0)
    have memory : ready.mem = s.mem := initMemory.trans guardMemory
    let source := entries (bits := bits) (stride := stride) (s.readReg64 .x0) s.mem.read8
    have boot : ScanReady bits stride 0 ready := by
      exact ⟨count, initStride.trans ((frame .x2).trans size), shift,
        initLength.trans ((frame .x1).trans length), by rwa [base, memory]⟩
    have start : PrefixCorrect source (entries (ready.readReg64 .x0) ready.mem.read8) 0 := by
      rw [base, memory]
      exact prefix_empty source
    have done := scan_effect (2 ^ bits) 0 ready bitsPositive bitsFit (Nat.pos_of_ne_zero empty)
      multiple extent (Nat.zero_add _) boot source start
    have landed : (runDecoded finish finished) = (finished.writeReg64 .x0 0).setPC (finished.readReg64 .lr) := rfl
    rw [invocationCode, if_neg empty, run_append, run_append, run_append, landed]
    refine ⟨?_, ?_, done.link.trans (initLink.trans (frame .lr)), done.stack.trans (initSP.trans guardSP),
      done.live.trans (initLive.trans guardLive)⟩
    · funext row
      have position : first bits row < 0 + 2 ^ bits := by
        simp only [Nat.zero_add, first]
        exact lt_of_le_of_lt (Nat.min_le_left _ _) row.isLt
      have values := done.result row
      rw [if_pos position] at values
      simpa only [entries, base, Arm64.State.setPC, source] using values
    · simp [Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0]

end Crypto.KzgBitReversal.ARM64
