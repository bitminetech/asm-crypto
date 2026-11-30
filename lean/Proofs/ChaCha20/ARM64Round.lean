import Proofs.ChaCha20.ARM64Code
import Proofs.ChaCha20.Round
import Proofs.ARM64.ImportedRound

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported
open EthLib.Base (rotl32)
open EthLib.Cryptography.ChaCha20Poly1305 (State doubleRound)

def slotReg (i : Slot) : Arm64.Reg := .gpr (BitVec.ofNat 5 i.val)

def rightCount : Rotation → Nat
  | .by16 => 16
  | .by12 => 20
  | .by8 => 24
  | .by7 => 25

def armInstruction : WordInstruction → Arm64.Instr
  | .add d s => .addSubShift .W32 .ADD (slotReg d) (slotReg d) (slotReg s) .LSL 0
  | .xor d s => .logicalShift .W32 .EOR (slotReg d) (slotReg d) (slotReg s) .LSL 0
  | .rotate d count => .extr .W32 (slotReg d) (slotReg d) (slotReg d) (rightCount count)

def blockRoutine : Crypto.HMACSHA256.Routine :=
  ⟨blockOffset, blockInstructions.foldl (· ++ ·) #[]⟩

def roundStart : Nat := 0x54

def loopControl : Nat := 0x1d4

def roundBytes : List (Array UInt8) :=
  (blockInstructions.drop (roundStart / 4)).take ((loopControl - roundStart) / 4)

def decodeChunk (bytes : Array UInt8) : Option Arm64.Instr :=
  Crypto.HMACSHA256.ARM64.decodeAt ⟨0, bytes⟩ 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem round_decoded :
    roundBytes.mapM decodeChunk = some (doubleCode.map armInstruction) := by decide +kernel

def readWords (cpu : Arm64.State) : State :=
  Vector.ofFn fun i => UInt32.ofBitVec (cpu.readReg32 (slotReg i))

private theorem slotNat (i : Slot) : (BitVec.ofNat 5 i.val).toNat = i.val := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := i.isLt
  omega

private theorem slotGeneral (i : Slot) : BitVec.ofNat 5 i.val ≠ 31#5 := by
  intro bad
  have h := congrArg BitVec.toNat bad
  rw [slotNat] at h
  have := i.isLt
  change i.val = 31 at h
  omega

private theorem readWords_write (cpu : Arm64.State) (d : Slot) (w : UInt32) :
    readWords ((cpu.writeReg32 (slotReg d) w.toBitVec).advancePC) =
      (readWords cpu).set d w := by
  apply Vector.ext
  intro i hi
  let j : Slot := ⟨i, hi⟩
  have eq : BitVec.ofNat 5 j.val = BitVec.ofNat 5 d.val ↔ d.val = i := by
    rw [← BitVec.toNat_inj, slotNat, slotNat]
    exact eq_comm
  simp only [readWords, Vector.getElem_ofFn, Vector.getElem_set, Arm64.State.readReg32,
    Arm64.State.writeReg32, slotReg, reg_advance, reg_write_gpr]
  change UInt32.ofBitVec
    ((if BitVec.ofNat 5 j.val = 31#5 then 0
      else if BitVec.ofNat 5 d.val = 31#5 then cpu.readReg64 (.gpr (BitVec.ofNat 5 j.val))
      else if BitVec.ofNat 5 j.val = BitVec.ofNat 5 d.val then w.toBitVec.zeroExtend 64
      else cpu.readReg64 (.gpr (BitVec.ofNat 5 j.val))).truncate 32) = _
  simp [slotGeneral j, slotGeneral d, eq]
  split <;> simp_all [j]

private theorem extract_duplicate (w : BitVec 32) (l r : Nat) (width : l + r = 32) :
    (((w ++ w) >>> r).setWidth 32) = (w <<< l) ||| (w >>> r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append]
  by_cases lower : i < l
  · have within : r + i < 32 := by omega
    simp only [if_pos within, lower, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
  · have beyond : 32 ≤ r + i := by omega
    have zero : w.getLsbD (r + i) = false := BitVec.getLsbD_of_ge _ _ beyond
    have same : r + i - 32 = i - l := by omega
    simp only [if_neg (by omega : ¬r + i < 32), lower, decide_false, Bool.not_false,
      Bool.true_and, zero, Bool.or_false, same]

private theorem extract_rotation (w : BitVec 32) (count : Rotation) :
    (((w ++ w) >>> (rightCount count % 32)).truncate 32) =
      (rotl32 (UInt32.ofBitVec w) count.left).toBitVec := by
  cases count
  · exact extract_duplicate w 16 16 (by decide)
  · exact extract_duplicate w 12 20 (by decide)
  · exact extract_duplicate w 8 24 (by decide)
  · exact extract_duplicate w 7 25 (by decide)

def execute (instruction : Arm64.Instr) (cpu : Arm64.State) : Arm64.State :=
  Arm64.execInstWithSvc Arm64.noSyscalls instruction cpu

private theorem execute_word (cpu : Arm64.State) (op : WordInstruction) :
    ∃ (d : Slot) (v : UInt32),
      execute (armInstruction op) cpu = (cpu.writeReg32 (slotReg d) v.toBitVec).advancePC ∧
      WordInstruction.step (readWords cpu) op = (readWords cpu).set d v := by
  cases op with
  | add d s =>
    refine ⟨d, (readWords cpu)[d] + (readWords cpu)[s], ?_, rfl⟩
    simp [execute, armInstruction, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg32,
      Arm64.shiftVal, Arm64.shift32, BitVec.truncate_eq_setWidth, addWithCarry32_add,
      readWords]
  | xor d s =>
    refine ⟨d, (readWords cpu)[d] ^^^ (readWords cpu)[s], ?_, rfl⟩
    simp [execute, armInstruction, Arm64.execInstWithSvc, Arm64.evalLogical,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg32,
      Arm64.shiftVal, Arm64.shift32, BitVec.truncate_eq_setWidth, readWords]
  | rotate d count =>
    refine ⟨d, rotl32 (readWords cpu)[d] count.left, ?_, rfl⟩
    simp [execute, armInstruction, Arm64.execInstWithSvc, Arm64.State.writeReg,
      Arm64.State.writeReg32, readWords, extract_rotation, BitVec.truncate_eq_setWidth]

theorem execute_round_operations (ops : List WordInstruction) (cpu : Arm64.State) :
    let result := runDecoded (ops.map armInstruction) cpu
    readWords result = ops.foldl WordInstruction.step (readWords cpu) ∧
      stable result = stable cpu ∧ nonvolatile result = nonvolatile cpu ∧
      result.readReg64 .x16 = cpu.readReg64 .x16 ∧
      result.pc = cpu.pc + BitVec.ofNat 64 (4 * ops.length) := by
  induction ops generalizing cpu with
  | nil => simp [runDecoded]
  | cons op ops ih =>
    obtain ⟨d, v, hexec, hmodel⟩ := execute_word cpu op
    have small : (BitVec.ofNat 5 d.val).toNat < 18 := by rw [slotNat]; exact Nat.lt_trans d.isLt (by decide)
    have n16 : BitVec.ofNat 5 d.val ≠ 16#5 := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [slotNat] at eq
      have := d.isLt
      change d.val = 16 at eq
      omega
    have hn := ih (execute (armInstruction op) cpu)
    simp only [List.map_cons, List.foldl_cons, List.length_cons, runDecoded]
    rw [hmodel]
    obtain ⟨hw, hs, hv, h16, hp⟩ := hn
    refine ⟨hw.trans ?_, hs.trans ?_, hv.trans ?_, h16.trans ?_, hp.trans ?_⟩
    · rw [hexec, readWords_write]
    · simp [hexec, Arm64.State.writeReg32, slotReg]
    · rw [hexec, nv_advance]
      exact nv_write_gpr cpu _ _ small
    · simp [hexec, Arm64.State.writeReg32, slotReg, Arm64.Reg.x16, Ne.symm n16]
    · simp [hexec, Arm64.State.writeReg32, slotReg, Nat.mul_succ, BitVec.ofNat_add,
        BitVec.add_assoc, BitVec.add_comm (4#64)]

theorem round_computes (cpu : Arm64.State) :
    (roundBytes.mapM decodeChunk).map
      (fun code => readWords (runDecoded code cpu)) = some (doubleRound (readWords cpu)) := by
  rw [round_decoded, Option.map_some, Option.some.injEq,
    (execute_round_operations doubleCode cpu).1, double_code]

end Crypto.ChaCha20.ARM64
