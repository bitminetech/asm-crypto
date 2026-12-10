import Proofs.ModularAdd.ARMSubtract
import Proofs.Ed25519ScalarAdd.ARMMemory
import Proofs.Ed25519ScalarAdd.ARMReplay

namespace Crypto.Ed25519.ScalarAdd.ARM64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters decoded_register_frame)
open Crypto.Poly1305.ARM64 (run_append)

def armBody : List Arm64.Instr := armInputs ++ addCode ++ armModulus ++ subtractCode ++ selectCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem code_parts : code = armBody ++ armFinish := by decide +kernel

def execute (s : Arm64.State) : Arm64.State := runDecoded code s

structure Access (s : Arm64.State) : Prop where
  left : ReadBlock s.mem (s.readReg64 .x0)
  right : ReadBlock s.mem (s.readReg64 .x1)
  modulus : ReadBlock s.mem (s.readReg64 .x2)
  output : WriteBlock s.mem (s.readReg64 .x3)

def options (r : Nat) : Bool := r < 4 || r == 30

private theorem protect_args (ops : List Arm64.Instr) (s : Arm64.State)
    (checked : ops.all (preservesRegisters options) = true) :
    (runDecoded ops s).readReg64 .x3 = s.readReg64 .x3 ∧
    (runDecoded ops s).readReg64 .x2 = s.readReg64 .x2 ∧
    (runDecoded ops s).readReg64 .lr = s.readReg64 .lr := by
  have h := decoded_register_frame options ops s checked
  exact ⟨h.regs 3#5 (by decide), h.regs 2#5 (by decide), h.regs 30#5 (by decide)⟩

theorem serial_effect (s : Arm64.State) (can : Access s) :
    let out := execute s
    let a := readLimbs s.mem (s.readReg64 .x0)
    let b := readLimbs s.mem (s.readReg64 .x1)
    let m := readLimbs s.mem (s.readReg64 .x2)
    out.mem = writeLimbs s.mem (s.readReg64 .x3) (selectLimbs a b m) ∧ out.status = s.status ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0 := by
  let loaded := runDecoded armInputs s
  let summed := runDecoded addCode loaded
  let withModulus := runDecoded armModulus summed
  let reduced := runDecoded subtractCode withModulus
  let selected := runDecoded selectCode reduced
  let a := readLimbs s.mem (s.readReg64 .x0)
  let b := readLimbs s.mem (s.readReg64 .x1)
  let m := readLimbs s.mem (s.readReg64 .x2)
  let sum := addLimbs a b
  let diff := subLimbs sum.1 m
  obtain ⟨loadedA, loadedB, loadedMem, loadedLive, loadedSp⟩ := load_inputs s can.left can.right
  obtain ⟨summedA, summedCarry, _, summedSp, summedLive, summedMem⟩ := add_registers loaded
  change lowRegs loaded = a at loadedA
  change highRegs loaded = b at loadedB
  rw [loadedA, loadedB] at summedA summedCarry
  have summedArgs : summed.readReg64 .x2 = s.readReg64 .x2 := by
    have same := (protect_args (armInputs ++ addCode) s (by decide +kernel)).2.1
    rwa [run_append] at same
  have modRead : ReadBlock summed.mem (summed.readReg64 .x2) := by
    rw [summedMem, loadedMem, summedArgs]
    exact can.modulus
  obtain ⟨withA, withM, withCarry, withMem, withLive, withSp⟩ := load_modulus summed modRead
  rw [summedMem, loadedMem, summedArgs] at withM
  obtain ⟨reduceA, reduceDiff, reduceCarry, _, reduceSp, reduceLive, reduceMem⟩ :=
    subtract_registers withModulus sum.2 (withCarry.trans summedCarry)
  rw [withA, summedA, withM] at reduceDiff reduceCarry
  obtain ⟨selectA, _, selectSp, selectLive, selectMem⟩ := select_registers reduced
  rw [reduceCarry, reduceA, withA, summedA, reduceDiff] at selectA
  have selectedLimbs : lowRegs selected = selectLimbs a b m := by
    change lowRegs selected = if sum.2.toNat < diff.2.toNat then sum.1 else diff.1
    simp only [decide_eq_true_eq] at selectA
    change lowRegs selected = (if diff.2.toNat ≤ sum.2.toNat then diff.1 else sum.1) at selectA
    by_cases needsOriginal : sum.2.toNat < diff.2.toNat
    · rw [selectA, if_neg (Nat.not_le_of_lt needsOriginal), if_pos needsOriginal]
    · rw [selectA, if_pos (Nat.le_of_not_gt needsOriginal), if_neg needsOriginal]
  have selectedMem : selected.mem = s.mem :=
    selectMem.trans (reduceMem.trans (withMem.trans (summedMem.trans loadedMem)))
  have selectedArgs : selected.readReg64 .x3 = s.readReg64 .x3 ∧
       selected.readReg64 .lr = s.readReg64 .lr := by
    obtain ⟨a0, _, lr⟩ := protect_args armBody s (by decide +kernel)
    simp only [armBody, run_append] at a0 lr
    exact ⟨a0, lr⟩
  have writable : WriteBlock selected.mem (selected.readReg64 .x3) := by
    rw [selectedMem, selectedArgs.1]
    exact can.output
  obtain ⟨endMem, endLive, endPC, endSp, endResult⟩ := finish_effect selected writable
  rw [selectedMem, selectedArgs.1, selectedLimbs] at endMem
  simp only [execute, code_parts, armBody, run_append]
  exact ⟨endMem, endLive.trans (selectLive.trans (reduceLive.trans (withLive.trans (summedLive.trans loadedLive)))),
    endPC.trans selectedArgs.2, endSp.trans (selectSp.trans (reduceSp.trans (withSp.trans (summedSp.trans loadedSp)))), endResult⟩

end Crypto.Ed25519.ScalarAdd.ARM64
