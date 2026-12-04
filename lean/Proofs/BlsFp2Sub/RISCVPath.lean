import Proofs.BlsFp2Sub.RISCVSerial
import Proofs.BlsFpSub.RISCVPath
import Proofs.RISCV64.Generated.SailBlsFp2SubDecode

namespace Crypto.BlsFp2Sub.RISCV64

open Crypto.BlsFp2Add.RISCV64 (args enter callOffset reservedMemory lowerSetup lower_setup upperSetup upper_setup)
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append)
open Crypto.Poly1305.RISCV64 (callerLeave callerEnter)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_public publicPath)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment CheckedSailImage decodeAt Replay)
open Crypto.RISCV64.SailPort

def allocate : List Op := enter.take 1
def enterAfterAllocate : List Op := enter.drop 1
def setupUpperCode : List Op := (args true).map .core
def loadSaved : List Op := ((callerLeave 0).map .core).take 13
def returnAfterSaved : List Op := ((callerLeave 0).map .core).drop 13

theorem enter_parts : enter = allocate ++ enterAfterAllocate := by decide +kernel

theorem leave_parts : (callerLeave 0).map Op.core = loadSaved ++ returnAfterSaved := by decide +kernel

set_option maxRecDepth 10000 in
theorem path_checks :
    checkFragment riscvInstructions 0 allocate = true ∧
    checkFragment riscvInstructions 2 enterAfterAllocate = true ∧
    checkFragment riscvInstructions 40 [callInstruction false] = true ∧
    checkFragment riscvInstructions 44 setupUpperCode = true ∧
    checkFragment riscvInstructions 56 [callInstruction true] = true ∧
    checkFragment riscvInstructions 60 loadSaved = true ∧
    checkFragment riscvInstructions 86 returnAfterSaved = true := by
  decide +kernel

theorem effect_checks :
    sizedPhaseChecked 112 [] [] allocate = true ∧
    sizedPhaseChecked 112 [] [2] enterAfterAllocate = true ∧
    sizedPhaseChecked 112 [] [] setupUpperCode = true ∧
    sizedPhaseChecked 112 [] [] [callInstruction false] = true ∧
    sizedPhaseChecked 112 [] [] [callInstruction true] = true ∧
    sizedPhaseChecked 112 [2] [] loadSaved = true ∧
    sizedPhaseChecked 112 [] [] returnAfterSaved = true := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem sail_image : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp2subDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp2subDecodeStartsComplete]
  exact List.mem_range.mpr fits

def observation (s : CPU) : List (List Access) :=
  observations enter s ++
  observations [callInstruction false] (lowerSetup s) ++
  observations leafCode (firstCall s) ++
  observations setupUpperCode (afterFirst s) ++
  observations [callInstruction true] (upperSetup (afterFirst s)) ++
  observations leafCode (lastCall s) ++
  observations ((callerLeave 0).map .core) (afterLast s)

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2#5 = t.reg 2#5
  link : s.reg 1#5 = t.reg 1#5
  output : s.reg 10#5 = t.reg 10#5
  left : s.reg 11#5 = t.reg 11#5
  right : s.reg 12#5 = t.reg 12#5

theorem after_allocate (s : CPU) :
    let out := runDecoded allocate s
    out.pc = s.pc + 2#64 ∧ out.reg 2#5 = (stack s).base := by
  simp (config := {decide := true}) [allocate, enter, callerEnter, runDecoded,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, stack, Crypto.Poly1305.RISCV64.savedBase, BitVec.sub_eq_add_neg]

private theorem after_loads (s : CPU) :
    let out := runDecoded loadSaved s
    out.pc = s.pc + 26#64 := by
  have step := Crypto.AES128CTR.RISCV64.linear_run_pc loadSaved s (by decide +kernel)
  exact step

private theorem empty_registers (s t : CPU) : ∀ r ∈ ([] : List Reg) ++ [], s.reg r = t.reg r := by
  simp

private theorem frame_register (s t : CPU) (stackEqual : s.reg 2#5 = t.reg 2#5) :
    ∀ r ∈ ([2] : List Reg), s.reg r = t.reg r := by
  intro r member
  have : r = 2#5 := by simpa using member
  subst r
  exact stackEqual

set_option maxRecDepth 8192 in
theorem public_trace {s t : CPU} (leftBoundary : Boundary s) (rightBoundary : Boundary t)
    (same : SamePublic s t) : observation s = observation t := by
  have stackBase : (stack s).base = (stack t).base := by
    simp only [stack, Crypto.Poly1305.RISCV64.savedBase, same.sp]
  have allocatePC : (runDecoded allocate s).pc = (runDecoded allocate t).pc := by
    rw [(after_allocate s).1, (after_allocate t).1, same.pc]
  have allocateSP : (runDecoded allocate s).reg 2#5 = (runDecoded allocate t).reg 2#5 :=
    (after_allocate s).2.trans (stackBase.trans (after_allocate t).2.symm)
  have start := sized_phase_public effect_checks.1 (by decide +kernel) same.pc (empty_registers s t)
  have saved := sized_phase_public effect_checks.2.1 (by decide +kernel) allocatePC
    (frame_register _ _ allocateSP)
  have entryObs : observations enter s = observations enter t := by
    rw [enter_parts]
    simp only [Crypto.AES128CTR.RISCV64.observations_append]
    exact congrArg₂ List.append start saved
  have lowSetupS := lower_setup s
  have lowSetupT := lower_setup t
  have lowerPC : (lowerSetup s).pc = (lowerSetup t).pc := by rw [lowSetupS.pc, lowSetupT.pc, same.pc]
  have lowerCall := sized_phase_public effect_checks.2.2.2.1 (by decide +kernel)
    lowerPC (empty_registers _ _)
  have leafLow : Crypto.BlsFpSub.RISCV64.SamePublic (firstCall s) (firstCall t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (dispatch false (lowerSetup s)).pc = (dispatch false (lowerSetup t)).pc
      rw [dispatch_target s false _ lowSetupS.pc, dispatch_target t false _ lowSetupT.pc, calleeAddr, calleeAddr, same.pc]
    · change (dispatch false (lowerSetup s)).reg 11#5 = (dispatch false (lowerSetup t)).reg 11#5
      rw [dispatch_reg _ _ _ (by decide), dispatch_reg _ _ _ (by decide), lowSetupS.left, lowSetupT.left, same.left]
    · change (dispatch false (lowerSetup s)).reg 12#5 = (dispatch false (lowerSetup t)).reg 12#5
      rw [dispatch_reg _ _ _ (by decide), dispatch_reg _ _ _ (by decide), lowSetupS.right, lowSetupT.right, same.right]
    · change (dispatch false (lowerSetup s)).reg 10#5 = (dispatch false (lowerSetup t)).reg 10#5
      rw [dispatch_reg _ _ _ (by decide), dispatch_reg _ _ _ (by decide), lowSetupS.dst, lowSetupT.dst, same.output]
    · change (dispatch false (lowerSetup s)).reg 1#5 = (dispatch false (lowerSetup t)).reg 1#5
      rw [dispatch_link, dispatch_link, lowerPC]
    · change (dispatch false (lowerSetup s)).reg 2#5 = (dispatch false (lowerSetup t)).reg 2#5
      rw [dispatch_reg _ _ _ (by decide), dispatch_reg _ _ _ (by decide), lowSetupS.sp, lowSetupT.sp, same.sp]
  have firstS := first_effect s leftBoundary
  have firstT := first_effect t rightBoundary
  have firstPC : (afterFirst s).pc = (afterFirst t).pc := by rw [firstS.pc, firstT.pc, same.pc]
  have upperSetupS := upper_setup (afterFirst s)
  have upperSetupT := upper_setup (afterFirst t)
  have upperPC : (upperSetup (afterFirst s)).pc = (upperSetup (afterFirst t)).pc := by
    rw [upperSetupS.2.1, upperSetupT.2.1, firstPC]
  have upperStart := sized_phase_public effect_checks.2.2.1 (by decide +kernel)
    firstPC (empty_registers _ _)
  have upperCall := sized_phase_public effect_checks.2.2.2.2.1 (by decide +kernel)
    upperPC (empty_registers _ _)
  have leafHigh : Crypto.BlsFpSub.RISCV64.SamePublic (lastCall s) (lastCall t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have site (a : CPU) (assumptions : Boundary a) : (upperSetup (afterFirst a)).pc = a.pc + 56#64 := by
        rw [(upper_setup (afterFirst a)).2.1, (first_effect a assumptions).pc, BitVec.add_assoc]
        rfl
      change (dispatch true (upperSetup (afterFirst s))).pc = (dispatch true (upperSetup (afterFirst t))).pc
      rw [dispatch_target s true _ (site s leftBoundary), dispatch_target t true _ (site t rightBoundary),
        calleeAddr, calleeAddr, same.pc]
    · change (dispatch true (upperSetup (afterFirst s))).reg 11#5 = (dispatch true (upperSetup (afterFirst t))).reg 11#5
      rw [dispatch_reg _ _ _ (by decide), dispatch_reg _ _ _ (by decide),
        upperSetupS.2.2.2.2.1, upperSetupT.2.2.2.2.1, firstS.left, firstT.left]
      exact congrArg (· + 48#64) same.left
    · change (dispatch true (upperSetup (afterFirst s))).reg 12#5 = (dispatch true (upperSetup (afterFirst t))).reg 12#5
      rw [dispatch_reg _ _ _ (by decide), dispatch_reg _ _ _ (by decide),
        upperSetupS.2.2.2.2.2, upperSetupT.2.2.2.2.2, firstS.right, firstT.right]
      exact congrArg (· + 48#64) same.right
    · change (dispatch true (upperSetup (afterFirst s))).reg 10#5 = (dispatch true (upperSetup (afterFirst t))).reg 10#5
      rw [dispatch_reg _ _ _ (by decide), dispatch_reg _ _ _ (by decide),
        upperSetupS.2.2.2.1, upperSetupT.2.2.2.1, firstS.dst, firstT.dst]
      exact congrArg (· + 48#64) same.output
    · change (dispatch true (upperSetup (afterFirst s))).reg 1#5 = (dispatch true (upperSetup (afterFirst t))).reg 1#5
      rw [dispatch_link, dispatch_link, upperPC]
    · change (dispatch true (upperSetup (afterFirst s))).reg 2#5 = (dispatch true (upperSetup (afterFirst t))).reg 2#5
      rw [dispatch_reg _ _ _ (by decide), dispatch_reg _ _ _ (by decide),
        upperSetupS.2.2.1, upperSetupT.2.2.1, firstS.stack, firstT.stack, stackBase]
  have lastS := last_effect s leftBoundary
  have lastT := last_effect t rightBoundary
  have lastPC : (afterLast s).pc = (afterLast t).pc := by rw [lastS.pc, lastT.pc, same.pc]
  have lastSP : (afterLast s).reg 2#5 = (afterLast t).reg 2#5 :=
    lastS.stack.trans (stackBase.trans lastT.stack.symm)
  have loads := sized_phase_public effect_checks.2.2.2.2.2.1 (by decide +kernel)
    lastPC (frame_register _ _ lastSP)
  have returnPC : (runDecoded loadSaved (afterLast s)).pc = (runDecoded loadSaved (afterLast t)).pc := by
    rw [after_loads, after_loads, lastPC]
  have returnSeq := sized_phase_public effect_checks.2.2.2.2.2.2 (by decide +kernel)
    returnPC (empty_registers _ _)
  have returnObs : observations ((callerLeave 0).map .core) (afterLast s) =
      observations ((callerLeave 0).map .core) (afterLast t) := by
    rw [leave_parts]
    simp only [Crypto.AES128CTR.RISCV64.observations_append]
    exact congrArg₂ List.append loads returnSeq
  simp only [observation, entryObs, lowerCall, Crypto.BlsFpSub.RISCV64.public_trace leafLow,
    upperStart, upperCall, Crypto.BlsFpSub.RISCV64.public_trace leafHigh, returnObs]

end Crypto.BlsFp2Sub.RISCV64
