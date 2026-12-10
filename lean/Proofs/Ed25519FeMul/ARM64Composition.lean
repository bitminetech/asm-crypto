import Proofs.Ed25519FeMul.ARM64Program
import Proofs.X25519Mul.ARM64Serial
import Proofs.Ed25519FeMul.ExactArithmetic

namespace Crypto.Ed25519.FeMul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Mul.ARM64 (mov movz)

private theorem reserve_permutation (s : Arm64.State) :
    runDecoded ([.addSubImm .W64 .SUB .sp .sp 64#12 false] ++ argumentPermutation) s =
      runDecoded (argumentPermutation ++ [.addSubImm .W64 .SUB .sp .sp 64#12 false]) s := by
  simp (config := {decide := true}) [argumentPermutation, mov, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x16]

private theorem status_return (s : Arm64.State) :
    runDecoded [movz .x0 0, .addSubImm .W64 .ADD .sp .sp 64#12 false, .ret .lr] s =
      (runDecoded [.addSubImm .W64 .ADD .sp .sp 64#12 false, .ret .lr] s).writeReg64 .x0 0 := by
  simp (config := {decide := true}) [movz, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.Reg.x0]


set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem composed_execution (s : Arm64.State) :
    runDecoded program s =
      (runDecoded Crypto.X25519.Mul.ARM64.program (runDecoded argumentPermutation s)).writeReg64 .x0 0 := by
  have commute := reserve_permutation s
  simp only [run_append] at commute
  simp only [program, Crypto.X25519.Mul.ARM64.program, Crypto.X25519.Mul.ARM64.entry,
    Crypto.X25519.Mul.ARM64.exit, List.append_assoc, run_append]
  rw [commute, status_return]


theorem permutation_facts (s : Arm64.State) :
    let t := runDecoded argumentPermutation s
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x2 ∧ t.readReg64 .x1 = s.readReg64 .x0 ∧
      t.readReg64 .x2 = s.readReg64 .x1 ∧ t.readReg64 .lr = s.readReg64 .lr := by
  simp (config := {decide := true}) [argumentPermutation, mov, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.shiftVal, Arm64.shift64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x16]


/-- Serial instruction semantics for the actual Ed body, before scheduling. -/
theorem serial_result (s : Arm64.State)
    (ops : Crypto.X25519.Add.ARM64.Operands (runDecoded argumentPermutation s))
    (aligned : (runDecoded argumentPermutation s).spAligned = true)
    (stack : Crypto.X25519.Mul.ARM64.StackRead (runDecoded argumentPermutation s).mem
        (Crypto.X25519.Mul.ARM64.scratch (runDecoded argumentPermutation s)) ∧
      Crypto.X25519.Mul.ARM64.StackWrite (runDecoded argumentPermutation s).mem
        (Crypto.X25519.Mul.ARM64.scratch (runDecoded argumentPermutation s))) :
    let t := runDecoded argumentPermutation s
    let out := runDecoded program s
    out.mem = Crypto.X25519.Add.ARM64.storeWords (Crypto.X25519.Mul.ARM64.stackImage t)
      (s.readReg64 .x2) (Crypto.X25519.Mul.ARM64.resultWords t) ∧
    out.sp = s.sp ∧ out.pc = s.readReg64 .lr ∧ out.status = s.status ∧
    out.readReg64 .x0 = 0 ∧
    (Crypto.X25519.Mul.ARM64.resultWords t).bytes =
      reference (Crypto.X25519.Add.ARM64.readWords s.mem (s.readReg64 .x0)).bytes
        (Crypto.X25519.Add.ARM64.readWords s.mem (s.readReg64 .x1)).bytes := by
  have fact := Crypto.X25519.Mul.ARM64.serial_effect (runDecoded argumentPermutation s) ops aligned stack
  obtain ⟨memory, sp, pc, status⟩ := fact
  obtain ⟨pMem, pSP, pStatus, pOut, pLeft, pRight, pLR⟩ := permutation_facts s
  rw [composed_execution]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Arm64.State.writeReg64, Arm64.State.writeReg, pOut] using memory
  · simpa [Arm64.State.writeReg64, Arm64.State.writeReg, pSP] using sp
  · simpa [Arm64.State.writeReg64, Arm64.State.writeReg, pLR] using pc
  · simpa [Arm64.State.writeReg64, Arm64.State.writeReg, pStatus] using status
  · simp [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  · simpa [Crypto.X25519.Mul.ARM64.resultWords, Crypto.X25519.Mul.ARM64.inputLeft,
      Crypto.X25519.Mul.ARM64.inputRight, pMem, pLeft, pRight] using
      (arm_reduction_exact (Crypto.X25519.Add.ARM64.readWords s.mem (s.readReg64 .x0))
        (Crypto.X25519.Add.ARM64.readWords s.mem (s.readReg64 .x1)))

end Crypto.Ed25519.FeMul.ARM64
