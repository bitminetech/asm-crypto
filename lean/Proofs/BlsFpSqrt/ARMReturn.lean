import Proofs.BlsFpSqrt.ARMCode
import Proofs.BlsG1Neg.ARM64CopyMemory
import Proofs.HMACSHA256.ARM64Return

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (pairCode copiedPairs copy_pairs copyRegion copy_pairs_memory WordGrants)
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code writeWords)
open Crypto.Poly1305.ARM64 (run_append)


def copySetup : List Instr :=
  [.addSubImm .W64 .ADD .x11 .sp 0 false, .addSubImm .W64 .ADD .x12 .x19 0 false]

def cleanup : List Instr := [.addSubImm .W64 .ADD .sp .sp 96 false] ++ restoreCode 96#64

def setStatus (status : BitVec 16) : Instr := .moveWide .W64 .MOVZ .x0 status 0

theorem return_shape :
    success = copySetup ++ pairCode 3 ++ [setStatus 0] ++ cleanup ∧
      failure = [setStatus 10] ++ cleanup := by
  decide +kernel

def copyStart (s : State) : State := runDecoded copySetup s

theorem copy_start (s : State) :
    (copyStart s).readReg64 .x11 = s.sp ∧ (copyStart s).readReg64 .x12 = s.readReg64 .x19 ∧
      (copyStart s).mem = s.mem ∧ (copyStart s).sp = s.sp := by
  simp [copyStart, copySetup, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write, addWithCarry64_add]

def copied (s : State) : State := copiedPairs 3 (copyStart s)

theorem copy_effect (s : State) (g : WordGrants s.mem s.sp (s.readReg64 .x19) 6) :
    runDecoded (copySetup ++ pairCode 3) s = copied s := by
  obtain ⟨src, dst, mem, _⟩ := copy_start s
  rw [run_append]
  apply copy_pairs
  change WordGrants (copyStart s).mem ((copyStart s).readReg64 .x11) ((copyStart s).readReg64 .x12) 6
  rw [src, dst, mem]
  exact g

theorem copy_memory (s : State)
    (srcValid : (⟨s.sp, 48⟩ : Region).Valid)
    (dstValid : (⟨s.readReg64 .x19, 48⟩ : Region).Valid)
    (disjoint : (⟨s.sp, 48⟩ : Region).Disjoint ⟨s.readReg64 .x19, 48⟩) :
    (copied s).mem = writeWords s.mem (s.readReg64 .x19)
      (fun i => s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i))) 6 := by
  obtain ⟨src, dst, mem, _⟩ := copy_start s
  have one : (copyRegion ((copyStart s).readReg64 .x11) 3).Valid := by
    rw [src]
    exact srcValid
  have two : (copyRegion ((copyStart s).readReg64 .x12) 3).Valid := by
    rw [dst]
    exact dstValid
  have apart : (copyRegion ((copyStart s).readReg64 .x11) 3).Disjoint
      (copyRegion ((copyStart s).readReg64 .x12) 3) := by
    rw [src, dst]
    exact disjoint
  unfold copied
  rw [copy_pairs_memory 3 (copyStart s) one two apart, src, dst, mem]

def released (s : State) : State :=
  (s.writeReg64 .sp (s.sp + 96#64)).setPC (s.pc + 4#64)

structure ReturnGrants (s : State) : Prop where
  aligned : (s.sp + 96#64) &&& 15#64 = 0#64
  read : ∀ i : Fin 12, s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem release_effect (s : State) :
    runDecoded [.addSubImm .W64 .ADD .sp .sp 96 false] s = released s := by
  simp [released, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.writeReg64, State.setPC, State.advancePC, addWithCarry64_add]

theorem cleanup_effect (s : State) (g : ReturnGrants s) :
    runDecoded cleanup s = restoreState (released s) 96#64 := by
  rw [cleanup, run_append, release_effect]
  apply return_code
  · change ((s.sp + 96#64) &&& 15#64 == 0#64) = true
    simp [g.aligned]
  · exact g.read

def reported (s : State) (status : BitVec 16) : State :=
  (s.writeReg64 .x0 (status.zeroExtend 64)).setPC (s.pc + 4#64)

theorem status_effect (s : State) (status : BitVec 16) :
    runDecoded [setStatus status] s = reported s status := by
  simp [setStatus, reported, runDecoded, execInstWithSvc, execMoveWide, State.advancePC,
    State.setPC, State.writeReg, State.writeReg64]

theorem failure_keeps_memory (s : State) (grants : ReturnGrants (reported s 10)) :
    (runDecoded failure s).mem = s.mem := by
  rw [return_shape.2, run_append, status_effect, cleanup_effect _ grants]
  rfl

end Crypto.BlsFpSqrt.ARM64
