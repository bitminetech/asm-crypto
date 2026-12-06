import Proofs.BlsSecretKey.ARMEntry

namespace Crypto.BlsSecretKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (WriteBlock writeLimbs readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt digestWords)
open Crypto.Kzg.FrSub (modulusWords)

attribute [local irreducible] ready

def decided (s : State) : State := runDecoded [failIfZero] (ready s)

def path (accepted : Bool) : List Instr :=
  entryPrefix ++ [failIfZero] ++ (if accepted then success else failure)

structure SerialResult (s out : State) (accepted : Bool) : Prop where
  branchTarget : (decided s).pc = s.pc + (if accepted then 72#64 else 88#64)
  nativeReturn : out.pc = s.readReg64 .lr
  status : out.readReg64 .x0 = if accepted then 0#64 else 4#64
  stack : out.sp = s.sp
  live : out.status = s.status
  memory : out.mem = if accepted then
    writeLimbs s.mem (s.readReg64 .x1) (digestWords s.mem (s.readReg64 .x0)) else s.mem

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
theorem serial (s : State) (input : Reads s.mem (s.readReg64 .x0)) (constant : Reads s.mem (pool s))
    (literal : readLimbs s.mem (pool s) = modulusWords) (writable : WriteBlock s.mem (s.readReg64 .x1))
    (accepted : Bool) (test : accepted = true ↔ validKey s) :
    SerialResult s (runDecoded (path accepted) s) accepted := by
  have result := ready_state s input constant literal
  have dest : (decided s).readReg64 .x1 = s.readReg64 .x1 := by
    rw [decided, branch]
    exact result.destination
  have mem : (decided s).mem = s.mem := by
    rw [decided, branch]
    exact result.memory
  have stack : (decided s).sp = s.sp := by
    rw [decided, branch]
    exact result.stack
  have live : (decided s).status = s.status := by
    rw [decided, branch]
    exact result.status
  have callee : (decided s).readReg64 .lr = s.readReg64 .lr := by
    rw [decided, branch]
    exact result.linkage
  have words : inputRegs (decided s) = digestWords s.mem (s.readReg64 .x0) := by
    rw [decided, branch]
    exact result.words
  have write : WriteBlock (decided s).mem ((decided s).readReg64 .x1) := by rwa [mem, dest]
  have pathPc : (decided s).pc = s.pc + (if accepted then 72#64 else 88#64) := by
    cases accepted
    · have failed : (ready s).readReg64 .x17 = 0#64 := Classical.byContradiction fun nz =>
        Bool.false_ne_true (test.mpr (result.check.mp nz))
      rw [decided, branch]
      simp [State.setPC, failed, result.pc, BitVec.add_assoc]
    · have good : (ready s).readReg64 .x17 ≠ 0#64 := result.check.mpr (test.mp rfl)
      rw [decided, branch]
      simp [State.setPC, good, result.pc, BitVec.add_assoc]
  have folded : runDecoded [failIfZero] (runDecoded entryPrefix s) = decided s := by
    simp only [decided, ready]
  cases accepted
  · simp only [path, Bool.false_eq_true, if_false, Crypto.Poly1305.ARM64.run_append, folded]
    rw [return_invalid]
    exact ⟨pathPc, callee, by simp [rejectedResult, State.setPC, State.writeReg64, State.readReg64, State.readReg, RegFile.read, RegFile.write], stack, live, mem⟩
  · simp only [path, if_true, Crypto.Poly1305.ARM64.run_append, folded]
    rw [return_valid _ write]
    exact ⟨pathPc, callee, by simp [acceptedResult, State.setPC, State.setMem, State.writeReg64, State.readReg64, State.readReg, RegFile.read, RegFile.write], stack, live, by simp [acceptedResult, State.setPC, State.setMem,
      State.writeReg64, State.writeReg, mem, dest, words]⟩

end Crypto.BlsSecretKey.ARM64
