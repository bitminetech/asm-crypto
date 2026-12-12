import Proofs.KzgFrPow.ARMCode
import Proofs.KzgFrInverse.ARMWordCopy

namespace Crypto.Kzg.FrPow.ARM64

open Arm64
open Crypto.Kzg.FrInverse.ARM64 (copyPair)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code restored_register savedRegister)
open Crypto.Poly1305.ARM64 (run_append)

def resultCursors : List Instr :=
  [.addSubImm .W64 .ADD .x11 .sp 0 false, .addSubImm .W64 .ADD .x12 .x19 0 false]

def resultPointers (s : State) : State :=
  ((s.writeReg64 .x11 s.sp).writeReg64 .x12 (s.readReg64 .x19)).setPC (s.pc + 8#64)

theorem result_cursors_effect (s : State) : runDecoded resultCursors s = resultPointers s := by
  simp (config := {decide := true}) [resultCursors, resultPointers, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    Reg.x11, Reg.x12, Reg.x19, BitVec.add_assoc]

open Crypto.X25519.Mul.ARM64 (movz)

def releaseLocals : List Instr := [movz .x0 0, .addSubImm .W64 .ADD .sp .sp 96 false]

def released (s : State) : State :=
  ((s.writeReg64 .x0 0).writeReg64 .sp (s.sp + 96#64)).setPC (s.pc + 8#64)

theorem release_effect (s : State) : runDecoded releaseLocals s = released s := by
  simp [releaseLocals, released, movz, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    addWithCarry64_add, State.readReg, State.writeReg, State.writeReg64, State.setPC, State.advancePC, BitVec.add_assoc]

structure Restoration (saved current : State) : Prop where
  stack : current.sp = saved.sp - 96#64
  aligned : current.spAligned = true
  readable : ∀ i : Fin 12, current.mem.canRead (current.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  preserved : ∀ i : Fin 12, current.mem.read64 (current.sp + BitVec.ofNat 64 (8 * i.val)) =
    saved.readReg64 (savedRegister i.val)

theorem restore_effect {saved current : State} (ready : Restoration saved current) :
    let out := runDecoded (restoreCode 96#64) current
    out.pc = saved.readReg64 .lr ∧ out.sp = saved.sp ∧ out.mem = current.mem ∧ out.status = current.status ∧
      out.readReg64 .x0 = current.readReg64 .x0 ∧
      ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = saved.readReg64 (savedRegister i.val) := by
  have exactState : runDecoded (restoreCode 96#64) current = restoreState current 96#64 :=
    return_code current _ ready.aligned ready.readable
  dsimp only
  change (runDecoded (restoreCode 96#64) current).pc = _ ∧ _
  rw [exactState]
  refine ⟨ready.preserved 1, ?_, rfl, rfl, ?_, fun i => (restored_register current 96#64 i).trans (ready.preserved i)⟩
  · change current.sp + 96#64 = saved.sp
    rw [ready.stack, BitVec.sub_add_cancel]
  · simp [restoreState, State.readReg64, State.writeReg64, State.setPC, State.setMem, RegFile.read, RegFile.write,
      Reg.x0, savedRegister]
    rfl

theorem power_return_split :
    finish = resultCursors ++ (copyPair ++ copyPair) ++ releaseLocals ++ restoreCode 96 := rfl

end Crypto.Kzg.FrPow.ARM64
