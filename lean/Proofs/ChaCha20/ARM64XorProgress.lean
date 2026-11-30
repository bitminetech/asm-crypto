import Proofs.ChaCha20.ARM64XorIteration

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

theorem guard_effect (cpu : Arm64.State) :
    runDecoded inputGuard cpu =
      cpu.setPC (cpu.pc + (if remainingBytes cpu = 0 then 116#64 else 4#64)) := by
  have zero : (cpu.readReg64 .x24 == 0#64) = decide (remainingBytes cpu = 0) := by
    by_cases h : cpu.readReg64 .x24 = 0#64
    · simp [remainingBytes, h]
    · have nz : remainingBytes cpu ≠ 0 := by
        intro eq
        apply h
        exact BitVec.eq_of_toNat_eq eq
      simp [h, nz]
  simp [inputGuard, runDecoded, execute, Arm64.execInstWithSvc, Arm64.State.readReg, zero,
    Arm64.State.advancePC, Arm64.State.setPC]
  split <;> cases cpu <;> rfl

def advanceChunk (s : Arm64.State) : Arm64.State :=
  let next := (s.writeReg64 .x22 (sourceBase s + 64#64)).writeReg64 .x23 (targetBase s + 64#64)
  (next.writeReg64 .x24 (s.readReg64 .x24 - 64#64)).setPC (s.pc - 68#64)

theorem advance_effect (cpu : Arm64.State) :
    runDecoded backToInputGuard cpu = advanceChunk cpu := by
  have subtraction (x : Address) :
      (Arm64.AddWithCarry64 x 0xffffffffffffffbf#64 true).1 = x + (-64#64) := by
    rw [← BitVec.sub_eq_add_neg]
    exact addWithCarry64_sub x 64#64
  cases cpu
  simp (config := { decide := true }) [backToInputGuard, advanceChunk, sourceBase, targetBase,
    runDecoded, execute, Arm64.execInstWithSvc, Arm64.evalAddSub, addWithCarry64_add,
    addWithCarry64_sub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x22,
    Arm64.Reg.x23, Arm64.Reg.x24, BitVec.sub_eq_add_neg, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, BitVec.add_assoc, subtraction]

theorem advance_chunk (cpu : Arm64.State) (full : 64 ≤ remainingBytes cpu) :
    let out := advanceChunk cpu
    out.mem = cpu.mem ∧ out.sp = cpu.sp ∧ out.status = cpu.status ∧
    sourceBase out = sourceBase cpu + 64#64 ∧ targetBase out = targetBase cpu + 64#64 ∧
    remainingBytes out = remainingBytes cpu - 64 ∧
    streamKey out = streamKey cpu ∧ streamNonce out = streamNonce cpu ∧ streamCounter out = streamCounter cpu := by
  have length := (cpu.readReg64 .x24).isLt
  have nat : (cpu.readReg64 .x24 - 64#64).toNat = remainingBytes cpu - 64 := by
    unfold remainingBytes at full ⊢
    rw [BitVec.toNat_sub]
    change (2 ^ 64 - 64 + (cpu.readReg64 .x24).toNat) % 2 ^ 64 = _
    have sum : 2 ^ 64 - 64 + (cpu.readReg64 .x24).toNat =
        (cpu.readReg64 .x24).toNat - 64 + 2 ^ 64 := by omega
    rw [sum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp (config := { decide := true }) [advanceChunk, sourceBase, targetBase, remainingBytes,
    streamKey, streamNonce, streamCounter, Arm64.State.readReg32,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24]
  exact nat

/-- Executes the wrapper's chunk loop until the decoded edge to its epilogue. -/
def runChunks : Nat → Arm64.State → Arm64.State
  | 0, cpu => runDecoded inputGuard cpu
  | count + 1, cpu =>
    let pc := runDecoded inputGuard cpu
    let done := runIteration pc
    if 64 ≤ remainingBytes cpu then
      runChunks count (runDecoded backToInputGuard done)
    else done

end Crypto.ChaCha20.ARM64
