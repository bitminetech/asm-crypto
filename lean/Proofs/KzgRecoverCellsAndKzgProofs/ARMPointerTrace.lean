import Proofs.KzgRecoverCellsAndKzgProofs.ARMLaunch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

variable {l : Layout} {v : Input} {s t : State}

private theorem offsets (s : State)
    (a : s.mem.canRead (s.readReg64 .x20 + 8#64) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    decodedEvents (code .pointers) s = observations s.pc s.sp (s.pc + 24#64)
      [[],load (s.readReg64 .x20 + 8#64),[],load (s.readReg64 .x21 + 8#64),[]] := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b
  simp (config := {decide := true}) [code,pointer,move,decodedEvents,instructionObservation,
    dataAccesses,observations,load,execInstWithSvc,execLdr,execAddSubShift,execAddSubImm,
    execLogicalShift,evalLogical,evalAddSub,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,a,b,BitVec.add_assoc]

attribute [local irreducible] screened

theorem Launch.log {c : Context} (d : Launch c l v s) (e : Launch c l v t)
    (sp : s.sp = t.sp) : pointerLog s = pointerLog t := by
  have pos := d.screen.2.trans e.screen.2.symm
  have stk : stack s = stack t := by simp only [stack,sp]
  have eq : bank (screened s) = bank (screened t) := by
    rw [d.args.1,e.args.1,workArgs,workArgs,initial,initial,stk]
  have i : (screened s).readReg64 .x20 = (screened t).readReg64 .x20 := congrArg Registers.indices eq
  have j : (screened s).readReg64 .x21 = (screened t).readReg64 .x21 := congrArg Registers.cells eq
  have arr {s : State} (e : Launch c l v s) :
      (screened s).mem.canRead ((screened s).readReg64 .x20 + 8#64) 8 = true ∧
      (screened s).mem.canRead ((screened s).readReg64 .x21 + 8#64) 8 = true := by
    have idx : (screened s).readReg64 .x20 = l.indices.area.base := congrArg Registers.indices e.args.1
    have cell : (screened s).readReg64 .x21 = l.cells.area.base := congrArg Registers.cells e.args.1
    rw [idx,cell,e.args.2.2.1]
    exact ⟨BatchImages.header_read e.entry.space.valid.indices (e.entry.read .indices) 8 (by decide),
      BatchImages.header_read e.entry.space.valid.cells (e.entry.read .cells) 8 (by decide)⟩
  have top : (screened s).sp = (screened t).sp := congrArg Registers.top eq
  rw [pointerLog,pointerLog,offsets _ (arr d).1 (arr d).2,offsets _ (arr e).1 (arr e).2,pos,top,i,j]

#print axioms Launch.log
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
