import Proofs.KzgRecoverCellsAndKzgProofs.ARMMoveOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Move
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Keep)

def source : Site → State → Address
  | .cell, s => s.readReg64 .x11
  | _, s => s.readReg64 .x10

def dest : Site → State → Address
  | .cell, s => s.readReg64 .x10
  | _, s => s.readReg64 .x9

def left : Site → State → Address
  | .cell, s => s.readReg64 .x12
  | _, s => s.readReg64 .x11

def tick (a : Site) (s : State) := runDecoded (iteration a) s

def Permit (a : Site) (s : State) :=
  s.mem.canRead (source a s) 8 = true ∧ s.mem.canRead (source a s + 8#64) 8 = true ∧
  s.mem.canWrite (dest a s) 8 = true ∧ s.mem.canWrite (dest a s + 8#64) 8 = true

def pair (m : Memory) (p q : Address) :=
  (m.write64 q (m.read64 p)).write64 (q + 8#64) (m.read64 (p + 8#64))

theorem effect (a : Site) (s : State) (h : Permit a s) :
    let t := tick a s
    Keep s t ∧ (t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28) ∧
    t.mem = pair s.mem (source a s) (dest a s) ∧
    source a t = source a s + 16#64 ∧ dest a t = dest a s + 16#64 ∧
    left a t = left a s - 1#64 ∧
    t.pc = if left a s - 1#64 = 0#64 then s.pc + 16#64 else s.pc := by
  have sub (x : Address) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 :=
    addWithCarry64_sub x 1#64
  have zero (x : Address) :
      (AddWithCarry64 x 18446744073709551614#64 true).2.z = (x - 1#64 == 0#64) :=
    congrArg (fun y => y == 0#64) (sub x)
  obtain ⟨r,d,w,f⟩ := h
  cases a
  all_goals simp (config := {decide := true}) [source,dest,State.readReg64,RegFile.read] at r d w f
  all_goals simp (config := {decide := true}) [tick,Keep,source,dest,left,iteration,pair,
    execStp,execLdp,State.setMem,Memory.writeSized,r,d,w,f,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,sub,zero,ConditionHolds,State.setPState,State.setPC,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    BitVec.add_assoc]
  all_goals
    split <;> rename_i test
    all_goals simp (config := {decide := true}) [State.readReg,State.readReg64,RegFile.read] at test
    all_goals simp (config := {decide := true}) [State.readReg,State.readReg64,RegFile.read,test]

#print axioms effect
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Move
