import Proofs.KzgBitReversal.ARM64Native
import Proofs.KzgCellIndices.ARM64Trace

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses InstructionObservation)
open Crypto.KzgCellIndices.ARM64 (observations observations_append observation)

def pairTrace (pc sp a b : Word) (last : Bool) : List InstructionObservation :=
  [observation pc (pc + 4) sp [⟨false, a, 8⟩, ⟨false, a + 8, 8⟩],
   observation (pc + 4) (pc + 8) sp [⟨false, b, 8⟩, ⟨false, b + 8, 8⟩],
   observation (pc + 8) (pc + 12) sp [⟨true, a, 8⟩, ⟨true, a + 8, 8⟩],
   observation (pc + 12) (pc + 16) sp [⟨true, b, 8⟩, ⟨true, b + 8, 8⟩],
   observation (pc + 16) (pc + 20) sp,
   observation (pc + 20) (if last then pc + 24 else pc) sp]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem pair_observations (s : Arm64.State)
    (ra : WordAccess s.mem (s.readReg64 .x12))
    (raHi : WordAccess s.mem (s.readReg64 .x12 + 8))
    (rb : WordAccess s.mem (s.readReg64 .x13))
    (rbHi : WordAccess s.mem (s.readReg64 .x13 + 8)) :
    observations exchange s = pairTrace s.pc s.sp (s.readReg64 .x12) (s.readReg64 .x13)
      (s.readReg64 .x14 == 16#64) := by
  rcases ra with ⟨ra, wa⟩
  rcases raHi with ⟨raHi, waHi⟩
  rcases rb with ⟨rb, wb⟩
  rcases rbHi with ⟨rbHi, wbHi⟩
  simp only [Arm64.Reg.x12, Arm64.Reg.x13] at ra raHi rb rbHi wa waHi wb wbHi
  change s.mem.canRead (s.readReg64 (.gpr 12#5) + 8#64) 8 = true at raHi
  change s.mem.canRead (s.readReg64 (.gpr 13#5) + 8#64) 8 = true at rbHi
  change s.mem.canWrite (s.readReg64 (.gpr 12#5) + 8#64) 8 = true at waHi
  change s.mem.canWrite (s.readReg64 (.gpr 13#5) + 8#64) 8 = true at wbHi
  have z (x : Word) : (Arm64.AddWithCarry64 x 18446744073709551599#64 true).2.z = (x == 16#64) := by
    change ((Arm64.AddWithCarry64 x (~~~16#64) true).1 == 0#64) = (x == 16#64)
    rw [Crypto.ARM64.Imported.addWithCarry64_sub]
    simp [BitVec.sub_eq_iff_eq_add]
  by_cases final : s.readReg64 (.gpr 14#5) = 16#64 <;>
    simp (config := {decide := true}) [observations, Crypto.KzgCellIndices.ARM64.execute, instructionObservation,
      dataAccesses, exchange, pairTrace, observation, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.State.writeReg, Arm64.State.readReg, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds, Arm64.MemWidth.bytes,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14,
      BitVec.add_assoc, z, final, ra, raHi, rb, rbHi, wa, waHi, wb, wbHi]
  all_goals simp (config := {decide := true}) [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.setPState,
    Arm64.State.writeReg64, Arm64.State.setMem, BitVec.add_assoc]

def exchangeTrace (pc sp : Word) : Nat → Word → Word → List InstructionObservation
  | 0, _, _ => []
  | n + 1, a, b => pairTrace pc sp a b (decide (n = 0)) ++ exchangeTrace pc sp n (a + 16) (b + 16)

theorem exchange_observes (n : Nat) (s : Arm64.State) (fits : 16 * n < 2 ^ 64)
    (count : s.readReg64 .x14 = BitVec.ofNat 64 (16 * n)) (grant : grantPairs s n) :
    observations (exchangeCode n) s =
      exchangeTrace s.pc s.sp n (s.readReg64 .x12) (s.readReg64 .x13) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let next := runDecoded exchange s
    have one := pair_iteration n s fits count grant
    obtain ⟨leftLo, rightLo⟩ := grant 0 (by omega)
    obtain ⟨leftHi, rightHi⟩ := grant 1 (by omega)
    change WordAccess s.mem (s.readReg64 .x12 + 0#64) at leftLo
    change WordAccess s.mem (s.readReg64 .x13 + 0#64) at rightLo
    rw [BitVec.add_zero] at leftLo rightLo
    rw [exchangeCode, observations_append, exchangeTrace, pair_observations s leftLo leftHi rightLo rightHi,
      ih next (by omega) one.count one.grants, one.left, one.right, one.stack, one.pc, count]
    by_cases last : n = 0
    · subst n
      rfl
    · have diff := mt (count_last n fits).mp last
      have no : (BitVec.ofNat 64 (16 * (n + 1)) == 16#64) = false := by simpa using diff
      simp only [last, no, decide_false, if_false]

end Crypto.KzgBitReversal.ARM64
