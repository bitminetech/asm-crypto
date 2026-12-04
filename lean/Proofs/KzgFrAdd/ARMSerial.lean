import Proofs.KzgFrAdd.ARMEffects
import Proofs.KzgFrSub.ARMSerial

namespace Crypto.Kzg.FrAdd.ARM64

open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrSub.ARM64 (armInputs armModulus armFinish lowRegs highRegs load_inputs load_modulus finish_effect)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

def constantAddr (s : Arm64.State) : Word := s.pc + BitVec.ofNat 64 arm64ModulusOffset

structure Operands (s : Arm64.State) : Prop where
  left : ReadBlock s.mem (s.readReg64 .x1)
  right : ReadBlock s.mem (s.readReg64 .x2)
  pool : ReadBlock s.mem (constantAddr s)
  poolValue : readLimbs s.mem (constantAddr s) = modulusWords
  output : WriteBlock s.mem (s.readReg64 .x0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem loaded_pc (s : Arm64.State) (a : ReadBlock s.mem (s.readReg64 .x1))
    (b : ReadBlock s.mem (s.readReg64 .x2)) :
    (runDecoded armInputs s).pc = s.pc + 16#64 := by
  simp (config := {decide := true}) [armInputs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, BitVec.add_assoc,
    a.first, a.second, a.third, a.fourth, b.first, b.second, b.third, b.fourth]

private theorem located (s : Arm64.State) :
    let out := runDecoded locateModulus s
    out.readReg64 .x12 = s.pc + BitVec.ofNat 64 (arm64ModulusOffset - 36) ∧
      lowRegs out = lowRegs s ∧ out.readReg64 .x11 = s.readReg64 .x11 ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [locateModulus, runDecoded, Arm64.execInstWithSvc,
    lowRegs, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x11, Arm64.Reg.x12]

def body : List Arm64.Instr :=
  armInputs ++ addCode ++ locateModulus ++ armModulus ++ subtractCode ++ selectCode

def execute (s : Arm64.State) := runDecoded code s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem serial_effect (s : Arm64.State) (can : Operands s) :
    let out := execute s
    let a := readLimbs s.mem (s.readReg64 .x1)
    let b := readLimbs s.mem (s.readReg64 .x2)
    out.mem = writeLimbs s.mem (s.readReg64 .x0) (selectLimbs a b modulusWords) ∧
      out.status = s.status ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp := by
  let loaded := runDecoded armInputs s
  let summed := runDecoded addCode loaded
  let addressed := runDecoded locateModulus summed
  let withModulus := runDecoded armModulus addressed
  let reduced := runDecoded subtractCode withModulus
  let selected := runDecoded selectCode reduced
  let a := readLimbs s.mem (s.readReg64 .x1)
  let b := readLimbs s.mem (s.readReg64 .x2)
  let sum := addLimbs a b
  let diff := subLimbs sum.1 modulusWords
  obtain ⟨loadedA, loadedB, loadedMem, loadedLive, loadedSp⟩ := load_inputs s can.left can.right
  obtain ⟨summedA, summedCarry, summedPc, summedSp, summedLive, summedMem⟩ := add_registers loaded
  change lowRegs loaded = a at loadedA
  change highRegs loaded = b at loadedB
  rw [loadedA, loadedB] at summedA summedCarry
  obtain ⟨location, keptSum, keptCarry, locateMem, locateLive, locateSp⟩ := located summed
  have poolAddress : addressed.readReg64 .x12 = constantAddr s := by
    rw [location, summedPc, loaded_pc s can.left can.right]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  have addressedMemory : addressed.mem = s.mem := locateMem.trans (summedMem.trans loadedMem)
  have modRead : ReadBlock addressed.mem (addressed.readReg64 .x12) := by
    rw [addressedMemory, poolAddress]
    exact can.pool
  obtain ⟨withA, withM, withCarry, withMem, withLive, withSp⟩ := load_modulus addressed modRead
  rw [addressedMemory, poolAddress, can.poolValue] at withM
  obtain ⟨reduceA, reduceDiff, reduceCarry, _, reduceSp, reduceLive, reduceMem⟩ :=
    subtract_registers withModulus sum.2 (withCarry.trans (keptCarry.trans summedCarry))
  rw [withA, keptSum, summedA, withM] at reduceDiff reduceCarry
  obtain ⟨selectA, _, selectSp, selectLive, selectMem⟩ := select_registers reduced
  rw [reduceCarry, reduceA, withA, keptSum, summedA, reduceDiff] at selectA
  have selectedLimbs : lowRegs selected = selectLimbs a b modulusWords := by
    change lowRegs selected = if sum.2.toNat < diff.2.toNat then sum.1 else diff.1
    simp only [decide_eq_true_eq] at selectA
    change lowRegs selected = (if diff.2.toNat ≤ sum.2.toNat then diff.1 else sum.1) at selectA
    by_cases needsOriginal : sum.2.toNat < diff.2.toNat
    · simpa [needsOriginal, Nat.not_le.mpr needsOriginal] using selectA
    · simpa [needsOriginal, Nat.le_of_not_gt needsOriginal] using selectA
  have selectedMemory : selected.mem = s.mem :=
    selectMem.trans (reduceMem.trans (withMem.trans addressedMemory))
  have outArgs : selected.readReg64 .x0 = s.readReg64 .x0 ∧ selected.readReg64 .lr = s.readReg64 .lr := by
    let keep : Nat → Bool := fun r => r == 0 || r == 30
    have frame := decoded_register_frame keep body s (by decide +kernel)
    have regs := And.intro (frame.regs 0#5 (by decide)) (frame.regs 30#5 (by decide))
    simpa only [body, run_append, selected, reduced, withModulus, addressed, summed, loaded] using regs
  have stores : WriteBlock selected.mem (selected.readReg64 .x0) := by
    rw [selectedMemory, outArgs.1]
    exact can.output
  obtain ⟨memory, active, pc, stack⟩ := finish_effect selected stores
  rw [selectedMemory, outArgs.1, selectedLimbs] at memory
  have run : execute s = runDecoded armFinish selected := by
    simp only [execute, code, run_append, selected, reduced, withModulus, addressed, summed, loaded]
  dsimp only
  rw [run]
  exact ⟨memory, active.trans (selectLive.trans (reduceLive.trans (withLive.trans (locateLive.trans (summedLive.trans loadedLive))))),
    pc.trans outArgs.2, stack.trans (selectSp.trans (reduceSp.trans (withSp.trans (locateSp.trans (summedSp.trans loadedSp)))))⟩

end Crypto.Kzg.FrAdd.ARM64
